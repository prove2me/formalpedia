-- Prove2me | solution 1 for GlobalTheory.exists_basis_unique_min_and_sums_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:41.249596+00:00
-- url     : https://prove2.me/submissions/20e4822b-ddda-4880-a62d-23842a164e09

import Mathlib
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReducedBasisOfLinearIndependent
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Theorems.hex_15.hex_9a.Thm_GlobalTheory_eq_zero_of_sum_eq_sum_add_nsmul
import Theorems.hex_a8.hex_30.Thm_GlobalTheory_exists_reduced_basis_unique_min_of_le
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_posDef_realExt_of_tendsto
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
open Module
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (q : QuadraticMap ℤ X ℝ), Filter.Tendsto q Filter.cofinite Filter.atTop → ∀ (d g N N' D : ℕ), finrank ℤ X = d → d ≤ g → 1 + 2 * (g : ℝ) * (2 : ℝ) ^ ((g : ℝ) / 2) < N → 2 * (D : ℝ) * ((g : ℝ) * (3 / 2 : ℝ) ^ g * (2 : ℝ) ^ ((g : ℝ) / 2 - 1)) * N < N' → ∃ e : Basis (Fin d) ℤ X, (∀ (i : Fin d) (μ : X), μ ≠ 0 → q (e i) < q (e i + N • μ) ∧ q (-e i) < q (-e i + N • μ)) ∧ ∀ (k : ℕ) (α β : Fin k → X), k ≤ D → (∀ j w, q (α j) ≤ q (α j + N • w)) → (∀ j w, q (β j) ≤ q (β j + N • w)) → ∀ w : X, ∑ j, α j = ∑ j, β j + N' • w → w = 0 := by
  intro X _ _ _ q hq d g N N' D hd hg hN hN'
  obtain ⟨e, -, h2, h3⟩ :=
    exists_reduced_basis_unique_min_of_le hd hg q (posDef_realExt_of_tendsto q hq)
  have h0 : (0 : ℝ) ≤ 2 * (g : ℝ) * (2 : ℝ) ^ ((g : ℝ) / 2) := by positivity
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨e, fun i μ hμ => ?_, fun k α β hk hα hβ w h => ?_⟩
  · have := h3 (N : ℤ) (by push_cast; linarith) i μ hμ
    simpa only [natCast_zsmul] using this
  · have key : ∀ γ : Fin k → X, (∀ j w, q (γ j) ≤ q (γ j + N • w)) → ∀ j i,
        |(e.repr (γ j) i : ℝ)| ≤
          (g : ℝ) * (3 / 2 : ℝ) ^ g * (2 : ℝ) ^ ((g : ℝ) / 2 - 1) * N := fun γ hγ j i => by
      have := h2 (N : ℤ) hN1 (γ j) (fun w => by simpa only [natCast_zsmul] using hγ j w) i
      simpa only [Int.cast_natCast] using this
    exact eq_zero_of_sum_eq_sum_add_nsmul e (by positivity) (by linarith) hk α β
      (key α hα) (key β hβ) w h
end GlobalTheory
