-- Prove2me | Theorems.hex_1c.hex_fd.Thm_EisertEntQIT_QuantumGames_example_6_3
-- name    : EisertEntQIT.QuantumGames.example_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:24.575658+00:00
-- url     : https://prove2.me/theorems/1cfd247f-f44f-5f8f-a484-d0a3b599b985
-- title:
--   Example 6.3 — with $S^{(6.3)}$ no pure Nash equilibrium; mixed equilibrium (6.40)-(6.41) pays 2.5, $(R,R)$ pays 2.25 (corrected: $(R,R)$ not the only self-dual equilibrium)
-- statement:
--   Quantum Prisoners' Dilemma with initial state $\rho=|\psi_{CC}\rangle\langle\psi_{CC}|$, both players allowed all local unitaries $S^{(6.3)}$.
--
--   1. (6.35)-(6.36) For every $\mathcal E_B\in S^{(6.3)}$ there is $\mathcal E_A\in S^{(6.3)}$ with $(\mathcal E_A\otimes\mathcal E_B)(\rho)=|\psi_{DC}\rangle\langle\psi_{DC}|$, so $P_A(\mathcal E_A,\mathcal E_B)=5$ and $P_B(\mathcal E_A,\mathcal E_B)=0$.
--   2. No pair of pure strategies in $S^{(6.3)}\times S^{(6.3)}$ is a Nash equilibrium.
--   3. With $\mathcal E_A^{(1)}=\mathbb 1$, $\mathcal E_A^{(2)}=\mathrm{diag}(-i,i)$, $\mathcal E_B^{(1)}=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, $\mathcal E_B^{(2)}=\begin{pmatrix}0&-i\\-i&0\end{pmatrix}$ (6.40)-(6.41), all unitary: $P_A(\mathcal E_A^{(i)},\mathcal E_B^{(i)})=0$, $P_B(\mathcal E_A^{(i)},\mathcal E_B^{(i)})=5$, $P_A(\mathcal E_A^{(i)},\mathcal E_B^{(3-i)})=5$, $P_B(\mathcal E_A^{(i)},\mathcal E_B^{(3-i)})=0$ for $i=1,2$ (6.42)-(6.43); the mixed strategies choosing $\mathcal E_A^{(1)},\mathcal E_A^{(2)}$, resp. $\mathcal E_B^{(1)},\mathcal E_B^{(2)}$, with probability $1/2$ each form a Nash equilibrium among all mixed strategies over $S^{(6.3)}$, with expected pay-off $2.5$ for Bob and for Alice. The dual pair (6.47) of this equilibrium (every pure strategy $U$ replaced by $QUQ^\dagger$, same probabilities) is equivalent in the sense of (6.4) to it, for both players and against every mixed strategy of the opponent.
--   4. (6.48)-(6.49), (6.52) Alice and Bob each have mixed strategies over $S^{(6.3)}$ realizing $R:\rho\mapsto\mathbb 1/4$, and every pair $(R,R)$ of such strategies is a Nash equilibrium in mixed strategies with $P_A(R,R)=P_B(R,R)=2.25$. By item 3, $(R,R)$ is not the single Nash equilibrium equivalent to its dual equilibrium, contrary to pp. 114-115.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - encoding: mixed quantum strategies (6.38)-(6.39): unitaries U⁽ⁱ⁾ chosen with probabilities p⁽ⁱ⁾; equilibrium in mixed strategies → MixedStrategy S63: a finitely supported probability weight on S63; the pay-off is evaluated on the final state (6.38); a mixed Nash equilibrium is the published IsPureNash of the game whose strategies are the mixed strategies; reason: a weight function is a finite list of pure strategies with probabilities (repeated entries merged); no instance changes
--   - reading: "with ρ given in Eq. (6.55)" → ρ = |ψ_CC⟩⟨ψ_CC| of Eq. (6.11); reason: Eq. (6.55) is introduced only later, in Example 6.5; Example 6.3 continues the game of Examples 6.1-6.2, whose initial state (6.11) is (6.55) at its maximally entangled value
--   - reading: Bob's mixed strategy (6.44) "together with p_A⁽¹⁾, ..., p_A⁽ⁿ⁾" → Bob's probabilities p_B⁽ʲ⁾ (any mixed strategy over S(6.3)); reason: (6.45) uses p_B⁽ʲ⁾; the subscript A is a typo
--   - reading: "lead to an expected pay-off for Bob of P_B(E_A,E_B) = 2.5" and "the game being symmetric, the same argument applies also to her" → both mixed pay-offs equal 5/2 and neither player gains by any mixed deviation; reason: the equilibrium claim for both players as the text concludes it
--   - reading: R is "the simple map ρ ↦ σ = 1/4" (6.48), realized by Alice as in (6.49) → any mixed strategy of Alice with Σ p_i (U_i ⊗ 1)ρ(U_i ⊗ 1)† = 1/4 and any of Bob with Σ q_j (1 ⊗ V_j)ρ(1 ⊗ V_j)† = 1/4; existence of both, and every such pair is a mixed Nash equilibrium with the stated pay-off; reason: the source identifies R with its action on the initial state; the clause holds for every realization
--   - correction: "There is a single Nash equilibrium (R, R) which is identical with its dual equilibrium" (p. 114), which makes (R, R) "the focal equilibrium" (p. 115) → (R, R) is a mixed Nash equilibrium paying 2.25, and the equilibrium (6.40)-(6.41) with probabilities 1/2, paying 2.5, is also equivalent to its dual; reason: counterexample: Q·1·Q† = 1, Q(−Q)Q† = −Q, QDQ† = −D and Q E_B⁽²⁾ Q† = −E_B⁽²⁾, so the dual pair of (6.40)-(6.41) induces the same channels as the original and every pay-off coincides (checked by hand and numerically, DISPROOF.md §3)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.3, p. 112

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

open scoped Matrix

namespace EisertEntQIT.QuantumGames

/-- **Example 6.3** (corrected: `(R, R)` is not the only equilibrium equivalent to its dual; the
equilibrium (6.40)-(6.41) is too) (Eisert, arXiv:quant-ph/0610253v1, pp. 112-115). In the quantum Prisoners'
Dilemma with initial state `ψ_CC` (6.11) and both players allowed all local unitaries `S^(6.3)`:
1. (6.35)-(6.36) for every `E_B ∈ S^(6.3)` there is `E_A ∈ S^(6.3)` with
   `(E_A ⊗ E_B)(ρ) = |ψ_DC⟩⟨ψ_DC|`, hence `P_A(E_A, E_B) = 5` and `P_B(E_A, E_B) = 0`;
2. no pair of pure strategies of `S^(6.3)` is a Nash equilibrium;
3. (6.40)-(6.43) with `E_A⁽¹⁾ = 1`, `E_A⁽²⁾ = diag(−i, i)`, `E_B⁽¹⁾ = [[0, 1], [−1, 0]]`,
   `E_B⁽²⁾ = [[0, −i], [−i, 0]]`: `P_A(E_A⁽ⁱ⁾, E_B⁽ⁱ⁾) = 0`, `P_B(E_A⁽ⁱ⁾, E_B⁽ⁱ⁾) = 5`,
   `P_A(E_A⁽ⁱ⁾, E_B⁽³⁻ⁱ⁾) = 5`, `P_B(E_A⁽ⁱ⁾, E_B⁽³⁻ⁱ⁾) = 0`, and the mixed strategies choosing
   each with probability `1/2` form a Nash equilibrium among all mixed strategies over `S^(6.3)`
   (6.38)-(6.39), with expected pay-off `2.5` for Bob (and, by symmetry, for Alice); its dual
   pair (6.47) (every pure strategy conjugated by `Q`) is equivalent (6.4) to it for both players,
   so, contrary to pp. 114-115, `(R, R)` (pay-off `2.25`) is not the single Nash equilibrium
   equivalent to its dual equilibrium;
4. (6.48)-(6.49), (6.52) there are mixed strategies of Alice and of Bob realizing the map
   `R : ρ ↦ 1/4`, and any such pair `(R, R)` is a Nash equilibrium in mixed strategies with
   `P_A(R, R) = P_B(R, R) = 2.25`. -/
theorem example_6_3 :
    (∀ EB ∈ S63, ∃ EA ∈ S63,
      localAction (projector psiCC) EA EB = projector (outcomeVec psiCC 1 0) ∧
      pdPayoffA EA EB = 5 ∧ pdPayoffB EA EB = 0) ∧
    (∀ EA EB : Op, ¬ IsNashEquilibrium S63 S63 pdPayoffA pdPayoffB EA EB) ∧
    (let EA : Fin 2 → Op := ![1, !![-Complex.I, 0; 0, Complex.I]]
     let EB : Fin 2 → Op := ![!![0, 1; -1, 0], !![0, -Complex.I; -Complex.I, 0]]
     (∀ i : Fin 2, EA i ∈ S63 ∧ EB i ∈ S63) ∧
     (∀ i : Fin 2, pdPayoffA (EA i) (EB i) = 0 ∧ pdPayoffB (EA i) (EB i) = 5 ∧
        pdPayoffA (EA i) (EB (1 - i)) = 5 ∧ pdPayoffB (EA i) (EB (1 - i)) = 0) ∧
     ∃ μA μB : MixedStrategy S63,
       μA.weights = Finsupp.single (EA 0) (1 / 2) + Finsupp.single (EA 1) (1 / 2) ∧
       μB.weights = Finsupp.single (EB 0) (1 / 2) + Finsupp.single (EB 1) (1 / 2) ∧
       CompetingChains.Cournot.IsPureNash (mixedPayoff psiCC pdTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC pdTableB (SA := S63) (SB := S63)) μA μB ∧
       mixedPayoff psiCC pdTableB μA μB = 5 / 2 ∧ mixedPayoff psiCC pdTableA μA μB = 5 / 2 ∧
       ∃ μA' μB' : MixedStrategy S63,
         μA'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μA.weights ∧
         μB'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μB.weights ∧
         StrategyEquivA (Set.univ : Set (MixedStrategy S63))
           (mixedPayoff psiCC pdTableA (SA := S63) (SB := S63))
           (mixedPayoff psiCC pdTableB (SA := S63) (SB := S63)) μA μA' ∧
         StrategyEquivB (Set.univ : Set (MixedStrategy S63))
           (mixedPayoff psiCC pdTableA (SA := S63) (SB := S63))
           (mixedPayoff psiCC pdTableB (SA := S63) (SB := S63)) μB μB') ∧
    ((∃ μ : MixedStrategy S63, RealizesRA psiCC μ) ∧ (∃ ν : MixedStrategy S63, RealizesRB psiCC ν) ∧
     ∀ μ ν : MixedStrategy S63, RealizesRA psiCC μ → RealizesRB psiCC ν →
       CompetingChains.Cournot.IsPureNash (mixedPayoff psiCC pdTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC pdTableB (SA := S63) (SB := S63)) μ ν ∧
       mixedPayoff psiCC pdTableA μ ν = 9 / 4 ∧ mixedPayoff psiCC pdTableB μ ν = 9 / 4) := by sorry

end EisertEntQIT.QuantumGames
