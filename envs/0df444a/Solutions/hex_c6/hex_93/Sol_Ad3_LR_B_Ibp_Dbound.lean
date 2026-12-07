-- Prove2me | solution 1 for Ad3.LR.B.Ibp.Dbound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:21.452061+00:00
-- url     : https://prove2.me/submissions/db38e16f-64d8-49af-a140-5616b75a0d78

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Theorems.hex_8b.hex_59.Thm_Ad3_LR_B_Ibp_norm_le_Pm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp
namespace Ad3.LR.B.Ibp
theorem _root_.solution (N : ℕ) (Ψ : M23 → ℂ) (B : ℝ)
    (hB : ∀ n ≤ N, ∀ X : M23, (1 + ‖X‖) ^ (N + 8) * ‖iteratedFDeriv ℝ n Ψ X‖ ≤ B)
    (h : M22) (n : ℕ) (hn : n ≤ N) (E0 : M23) (hE : ‖E0‖ ≤ 1) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖ ≤
      B / (1 + ‖h‖) ^ N * (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ)) := by
  obtain ⟨h1, h2⟩ := norm_le_Pm h x
  have hA : ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖ ≤ ‖iteratedFDeriv ℝ n Ψ (Pm h x)‖ := by
    refine ((iteratedFDeriv ℝ n Ψ (Pm h x)).le_opNorm _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hE)
  have hP : (1 + ‖h‖) ^ N * (1 + ‖Matrix.of h *ᵥ x‖) ^ 8 ≤ (1 + ‖Pm h x‖) ^ (N + 8) := by
    rw [pow_add]; gcongr
  have key : ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖ *
      ((1 + ‖h‖) ^ N * (1 + ‖Matrix.of h *ᵥ x‖) ^ 8) ≤ B := by
    calc _ ≤ ‖iteratedFDeriv ℝ n Ψ (Pm h x)‖ * (1 + ‖Pm h x‖) ^ (N + 8) :=
          mul_le_mul hA hP (by positivity) (norm_nonneg _)
      _ ≤ B := by rw [mul_comm]; exact hB n hn _
  have e8 : (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ)) = ((1 + ‖Matrix.of h *ᵥ x‖) ^ 8)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [e8, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  exact key
end Ad3.LR.B.Ibp
