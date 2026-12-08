-- Prove2me | Theorems.hex_22.hex_f0.Thm_HamSimLCU_theorem_3
-- name    : HamSimLCU.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:48.780385+00:00
-- url     : https://prove2.me/theorems/22f03e5b-cb82-5dba-87cd-b5c65059f76e
-- title:
--   Theorem 3 — linear combinations of unitaries: proportional to $V$ with $P_+\le k\Delta^2/4$ and $P_-\le4\kappa/(\kappa+1)^2$
-- statement:
--   Let $k\ge1$, $V=\sum_{q=1}^{k+1}C_qU_q$ with real $C_q\ne0$, unitaries $U_q$ with $\|U_q-U_{q'}\|\le\Delta$ for $q\ne q'$, and $\kappa=\Sigma_+/\Sigma_-$. The protocol of the proof is unitary. When every ancilla reads $0$ it applies $V/(\Sigma_++\Sigma_-)$, an operator proportional to $V$. On every unit input:
--
--   * the probability $P_+$ that some addition fails is at most $k\Delta^2/4$;
--   * the probability $P_-$ that all additions succeed and the subtraction fails is at most $4\kappa/(\kappa+1)^2$.
--
--   The protocol adds the positive terms recursively, $(((U_1+U_2)+U_3)+\cdots)$, and likewise the negative ones, using Lemma-2 circuits with deferred measurement. A final Lemma-2 circuit forms $\kappa A-B$.
--
--   Differences from the source:
--   - generalization: U_q in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
--   - reading: ‖U_q‖ = 1 → U_q unitary; reason: the algorithm applies controlled-U_q gates and iterates Lemma 2, which assumes unitaries
--   - reading: there exists a quantum algorithm that implements an operator proportional to V → the explicit protocol of the proof (lcuProtocol) is unitary and its all-zero block is V/(Σ₊ + Σ₋); reason: the proof's protocol is the witness; the explicit statement implies the existence claim
--   - reading: P₊ the probability of failing to add some pair; P₋ the probability of failing the subtraction → P₊ = probability that some addition qubit reads 1; P₋ = probability that all addition qubits read 0 and the subtraction qubit reads 1; both for every unit input; reason: deferred measurement as in the proof; P₋ is the joint probability, which is what P₊ + P₋ adds
--   - encoding: κ = Σ₊/Σ₋ (undefined when no coefficient is negative) → if only one sign occurs there is no subtraction (idle qubit), P₋ = 0 and Lean's x/0 = 0 gives κ = 0 and the bound 0; reason: only the undefined case is affected; the bound holds there trivially
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Theorem 3, p. 3

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

/-!
# Theorem 3 (arXiv:1202.5822v1, p. 3)

Let `V = ∑_{q=1}^{k+1} C_q U_q` with `k ≥ 1`, `C_q ≠ 0`, unitaries `U_q` with
`‖U_q − U_{q'}‖ ≤ ∆` for `q ≠ q'`, and `κ = Σ₊/Σ₋`. The protocol of the proof (`lcuProtocol`:
recursive Lemma-2 additions for the positive and the negative terms, then one Lemma-2
subtraction) is unitary, applies `V/(Σ₊ + Σ₋)` (an operator proportional to `V`) when every ancilla
reads `0`, and on every unit input the probability `P₊` of failing some addition is at most
`k∆²/4` and the probability `P₋` of failing the subtraction is at most `4κ/(κ+1)²`.
-/

namespace HamSimLCU

open Matrix

theorem theorem_3 {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : 1 ≤ k)
    (C : Fin (k + 1) → ℝ) (hC : ∀ q, C q ≠ 0) (U : Fin (k + 1) → Matrix ι ι ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup ι ℂ) (Δ : ℝ)
    (hΔ : ∀ q q', q ≠ q' → SparseHamSim.opNorm (U q - U q') ≤ Δ) :
    lcuProtocol C U ∈ Matrix.unitaryGroup (LcuAnc C × ι) ℂ ∧
    block (lcuProtocol C U) 0 0 =
      (((sigmaPlus C + sigmaMinus C : ℝ) : ℂ)⁻¹) • ∑ q, (C q : ℂ) • U q ∧
    ∀ ψ : ι → ℂ, SparseHamSim.IsUnitVec ψ →
      addFailProb (lcuProtocol C U) ψ ≤ (k : ℝ) * Δ ^ 2 / 4 ∧
      subFailProb (lcuProtocol C U) ψ ≤ 4 * kappa C / (kappa C + 1) ^ 2 := by sorry

end HamSimLCU
