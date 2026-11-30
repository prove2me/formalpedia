-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.orthant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:07:05.66161+00:00
-- url     : https://prove2.me/submissions/7cd4f4f3-9420-4bf8-a674-81d94a5e5afd

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {ι : Type} [Fintype ι] (c : ι → ℂ) (hc : ∀ i, (c i).re < 0) :
    Integrable (fun t : ι → ℝ => ∏ i, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => Complex.exp (c i * s)) (t i)) ∧
    ∫ t : ι → ℝ, ∏ i, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => Complex.exp (c i * s)) (t i) = ∏ i, -(c i)⁻¹ := by
  refine ⟨Integrable.fintype_prod (f := fun i => (Set.Ioi (0 : ℝ)).indicator fun s : ℝ => Complex.exp (c i * s))
    fun i => (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_mul_complex_Ioi (hc i) 0), ?_⟩
  rw [integral_fintype_prod_volume_eq_prod
    (fun i => (Set.Ioi (0 : ℝ)).indicator fun s : ℝ => Complex.exp (c i * s))]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi (hc i) 0]
  simp [neg_div]
end GlobalTheory.Chamber.DampedCone
