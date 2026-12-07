-- Prove2me | solution 1 for Ad3.LR.B.Ibp.Dint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:02.777362+00:00
-- url     : https://prove2.me/submissions/fe12a647-7514-4e1f-b227-1c40ef970648

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Theorems.hex_93.hex_f7.Thm_Ad3_LR_B_Ibp_cov
import Theorems.hex_c6.hex_93.Thm_Ad3_LR_B_Ibp_Dbound
import Theorems.hex_f4.hex_2d.Thm_Ad3_LR_B_Ibp_Ddiff
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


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
theorem _root_.solution (N : ℕ) (Ψ : M23 → ℂ) (B : ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hB : ∀ n ≤ N, ∀ X : M23, (1 + ‖X‖) ^ (N + 8) * ‖iteratedFDeriv ℝ n Ψ X‖ ≤ B)
    (h : M22) (hdet : (Matrix.of h).det ≠ 0) (n : ℕ) (hn : n ≤ N) (E0 : M23) (hE : ‖E0‖ ≤ 1) :
    Integrable (fun x => iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)) ∧
    ∫ x, ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖ ≤
      B / (1 + ‖h‖) ^ N * (|(Matrix.of h).det|⁻¹ * ∫ y : Fin 2 → ℝ, (1 + ‖y‖) ^ (-(8 : ℝ))) := by
  obtain ⟨hwi, hwe⟩ := cov h hdet
  have hc := (Ddiff Ψ hΨ h E0 n).continuous
  have hF : Integrable (fun x => iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)) :=
    (hwi.const_mul (B / (1 + ‖h‖) ^ N)).mono' hc.aestronglyMeasurable
      (ae_of_all _ (Dbound N Ψ B hB h n hn E0 hE))
  refine ⟨hF, ?_⟩
  calc ∫ x, ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖
      ≤ ∫ x, B / (1 + ‖h‖) ^ N * (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ)) :=
        integral_mono hF.norm (hwi.const_mul _) (Dbound N Ψ B hB h n hn E0 hE)
    _ = _ := by rw [integral_const_mul, hwe]
end Ad3.LR.B.Ibp
