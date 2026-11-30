-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_range_le_178b02d29959
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:17.484316+00:00
-- url     : https://prove2.me/submissions/bcb6ac07-1dc6-4e04-b2e2-e320adc37dc3

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_eq_619a623144ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (j : Fin (N + 1)) (hj : y j ≠ 0) :
    (dehomAt S y j).range ≤ chartRing S y (singleChart hj) := by
  have : dehomAt S y j = (chartRing S y (singleChart hj)).val.comp (aeval (ratio (S := S) hj)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dehomAt, cone_eq, coneGen, ratio, div_eq_mul_inv]
  rw [this]
  exact (AlgHom.range_comp_le_range _ _).trans (Subalgebra.range_val _).le
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
