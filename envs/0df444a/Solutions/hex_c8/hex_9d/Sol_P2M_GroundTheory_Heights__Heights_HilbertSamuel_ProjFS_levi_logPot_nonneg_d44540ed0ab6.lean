-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_levi_logPot_nonneg_d44540ed0ab6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:15:52.533934+00:00
-- url     : https://prove2.me/submissions/fa5d166d-9008-42b7-b206-82361b9f3ce6

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Theorems.hex_99.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
import Theorems.hex_c2.hex_61.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5
import Theorems.hex_95.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84
import Theorems.hex_c1.hex_14.Thm_P2M_GroundTheory_Heights__Heights_normSqSum_nonneg_226d948ae638
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_da.hex_60.Thm_ReciprocityTheory_AnForm_M_re_star_dot_hessC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
open ProjFS
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
theorem _root_.solution (z w : Fin N → ℂ) : 0 ≤ levi logPot z w := by
  have h := re_star_dot_hessC (logPot (N := N)) z (star w)
  conv_rhs at h => rw [star_star]
  rw [← h, hessC_logPot_eq_chernCoeff 0, Matrix.smul_mulVec, dotProduct_smul,
    chernCoeff_quadForm, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hq := one_add_normSqSum_pos z
  have hpi := Real.pi_pos
  have hCS := norm_dotProduct_sq_le z (star w)
  have hS0 := normSqSum_nonneg z
  have hX : 0 ≤ ∑ j, ‖(star w) j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  rw [sub_nonneg, inv_mul_le_iff₀ hq]
  nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
