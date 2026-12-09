# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Castronuovo–Dennunzio–Margara Question 5.6 on separating universality from strong universality

## Original statement

    For positive integers $n$ and $k$, let $\phi\colon\{0,1\}^n\to\{0,1\}$ be a Boolean local rule. A cell of the lifted automaton on $\mathbb Z$ contains a Boolean function of $k$ inputs. At each step, apply $\phi$ pointwise to the letters at $n$ consecutive sites in increasing order, starting at $i-\lfloor(n-1)/2\rfloor$ to update site $i$.
    
    A line seed starts with only the two constant functions and the $k$ coordinate projections, and equals a single constant function at all but finitely many sites. A seed is simple if each projection occurs exactly once. A seed is complete if every $k$-input Boolean function occurs as an entire letter at some site and some time $t\ge 0$ of its orbit.
    
    Do there exist $n,k$ and one rule $\phi$ of arity $n$ that is $k$-universal but fails to be strongly $k$-universal? That is, the rule admits a complete line seed and every simple line seed for the same rule and input count is incomplete.

## Source or original work

    Niccolò Castronuovo, Alberto Dennunzio, and Luciano Margara, Computing Functions Through the Orbits of Dynamical Systems: The Case of Cellular Automata, arXiv:2610.34096v1 (25 October 2026). §5, Question 5.6 (“Simple versus unrestricted completeness”), printed p. 24. The local update and its lift are in §2.2 on p. 8. Definitions 2.10–2.13 on pp. 10–11 give the seed families and completeness predicates.

## Definitions and assumptions

    Sites lie on the integer line $\mathbb Z$ and update simultaneously at integer times, starting at $t=0$. The local rule arity $n$ and the input count $k$ are positive. Either constant background is allowed at time zero, and it may evolve under the rule. Projections may repeat in the complete seed whose existence is sought.
