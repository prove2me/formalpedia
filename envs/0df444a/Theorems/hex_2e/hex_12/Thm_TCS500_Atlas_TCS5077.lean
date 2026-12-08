-- Prove2me | Theorems.hex_2e.hex_12.Thm_TCS500_Atlas_TCS5077
-- name    : TCS500.Atlas.TCS5077
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:07.354026+00:00
-- url     : https://prove2.me/theorems/2e12377d-9dae-53ab-836c-b359146fa837
-- title:
--   Exponential repetition of two-player entangled games (TCS-5077)
-- statement:
--   Does every finite two-player, one-round game $G$ with entangled value $\omega^{*}(G)<1$ admit a constant $c_{G}>0$ such that
--
--   $$
--   \omega^{*}(G^{\otimes n})\leq \exp(-c_{G}n)\qquad\text{for every integer }n\geq1?
--   $$
--
--    The repetition uses the unchanged game and requires winning every coordinate. The 2016 paper proves convergence to zero at a polynomial rate; an August 2026 manuscript claims the exponential bound, with verification limits recorded below.
--
--   A game is specified by finite nonempty question sets $X,Y$, finite nonempty answer sets $A,B$, a probability distribution $\mu$ on $X\times Y$, and a winning predicate $V:X\times Y\times A\times B\to\{0,1\}$. The referee samples $(x,y)$ from $\mu$, sends $x$ only to Alice and $y$ only to Bob, and accepts their answers $a,b$ exactly when $V(x,y,a,b)=1$. The two questions may be correlated, and some pairs may have probability zero.
--
--   Before receiving their questions, the players may share any finite-dimensional bipartite quantum state $\rho$ on $\mathcal H_{A}\otimes\mathcal H_{B}$. On question $x$, Alice applies a measurement $\{E^{x}_{a}:a\in A\}$; on question $y$, Bob applies $\{F^{y}_{b}:b\in B\}$. Each measurement is a family of positive semidefinite operators summing to the identity. Their conditional answer probability is
--
--
--   $$
--   \Pr[a,b\mid x,y]=\operatorname{Tr}\!\bigl(\rho(E^{x}_{a}\otimes F^{y}_{b})\bigr).
--   $$
--
--
--   They cannot communicate after receiving the questions. Shared randomness is permitted and can be incorporated into the shared state.
--
--   The entangled value $\omega^{*}(G)$ is the supremum of the winning probability over all such finite-dimensional states and local measurements. The dimensions have no fixed upper bound, and a strategy attaining the supremum need not exist. This is the finite-dimensional tensor-product model, not the possibly larger commuting-operator or general nonsignaling model. No efficiency restriction is placed on a strategy.
--
--   In $G^{\otimes n}$, the referee samples $n$ independent pairs from $\mu$, sends the complete tuple of Alice's questions to Alice and the complete tuple of Bob's questions to Bob, and receives answer tuples in $A^{n}$ and $B^{n}$. Acceptance requires $V(x_{i},y_{i},a_{i},b_{i})=1$ for every coordinate $i$.
--
--   Each player may use one joint local measurement depending on their entire tuple. Their shared state and its dimension may depend on $n$. Thus independent sampling by the referee does not force independent play. Product strategies give the lower bound $\omega^{*}(G^{\otimes n})\geq\omega^{*}(G)^{n}$; this is not the requested upper bound.
--
--   The constant $c_{G}$ may depend on the entire fixed game, including its soundness gap $1-\omega^{*}(G)$. It must be positive and independent of $n$, the strategy and its dimension. No universal optimal exponent or algorithm for computing $c_{G}$ is requested. A transformed game with added questions is a different game and cannot replace $G$ in this statement.
--
--   Prove the universal exponential upper bound in the stated strategy model, or exhibit one fixed finite game with value below one for which no positive $c_{G}$ works. A sequence of different games with progressively slower exponential constants is not a counterexample. Polynomial decay, convergence to zero, exponential decay only for a special game family, or amplification after changing the game does not settle the conjecture.
-- source:
--   TCS-5077, Exponential repetition of two-player entangled games, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5077. Yuen, Henry A Parallel Repetition Theorem for All Entangled Games, Introduction, pages 77:2–77:3: exponential Quantum Parallel Repetition Conjecture, polynomial-decay Theorem 1, and the distinction between repeating G and transforming it into another game. https://doi.org/10.4230/LIPIcs.ICALP.2016.77. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs5077).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS5077 :
    Atlas500.B.tcs5077 := by sorry
