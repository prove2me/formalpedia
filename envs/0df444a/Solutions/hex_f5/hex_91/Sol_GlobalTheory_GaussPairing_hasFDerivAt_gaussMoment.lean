-- Prove2me | solution 1 for GlobalTheory.GaussPairing.hasFDerivAt_gaussMoment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:02:05.800594+00:00
-- url     : https://prove2.me/submissions/85dae268-25e4-430e-befa-a134261a8699

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_ca.hex_75.Thm_GlobalTheory_GaussPairing_re_le_of_norm_sub_le
import Theorems.hex_bd.hex_07.Thm_GlobalTheory_GaussPairing_integrable_norm_pow_mul_exp
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_GaussPairing_continuous_integrand
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_GaussPairing_integrable_integrand
import Theorems.hex_63.hex_1d.Thm_GlobalTheory_GaussPairing_hasFDerivAt_integrand
import Theorems.hex_2a.hex_2f.Thm_GlobalTheory_GaussPairing_norm_integrandDeriv_le
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_GaussPairing_integrable_integrandDeriv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
namespace GlobalTheory.GaussPairing
theorem _root_.solution (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) {B : V →L[ℝ] V →L[ℝ] ℂ}
    (hB : B ∈ negDef) :
    HasFDerivAt (gaussMoment μ ys) (∫ x, integrandDeriv ys B x ∂μ) B := by
  obtain ⟨ε, hε, hBε⟩ := hB
  have hball : ∀ B' ∈ ball B (ε / 2), ∀ x, (B' x x).re ≤ -(ε / 2 * ‖x‖ ^ 2) := fun B' hB' =>
    re_le_of_norm_sub_le hBε (by rw [mem_ball, dist_eq_norm] at hB'; exact hB'.le)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun B' x => Complex.exp (B' x x) * diagProd ys x)
    (ball_mem_nhds B (by positivity : 0 < ε / 2))
    (bound := fun x => (ys.map (‖·‖)).prod *
      (‖x‖ ^ (2 * ys.length + 2) * Real.exp (-(ε / 2) * ‖x‖ ^ 2)))
    (Eventually.of_forall fun B' => (continuous_integrand B' ys).aestronglyMeasurable)
    (integrable_integrand μ hε hBε ys)
    (integrable_integrandDeriv μ hε hBε ys).aestronglyMeasurable
    (Eventually.of_forall fun x B' hB' => norm_integrandDeriv_le (hball B' hB') ys x)
    ((integrable_norm_pow_mul_exp μ _ (by positivity)).const_mul _)
    (Eventually.of_forall fun x B' _ => hasFDerivAt_integrand ys B' x)
end GlobalTheory.GaussPairing
