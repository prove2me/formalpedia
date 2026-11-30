-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:59.580976+00:00
-- url     : https://prove2.me/submissions/ee4a8fef-c97c-4a71-aeef-569f024951b7

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_8d.hex_14.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_coe_intCast_eq_zero_401af4ab2d0e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {n m : ℕ} (hm : 0 < m) (j : Fin n → ℤ) :
    gridPoint n m j ∈ torusTorsion n m := by
  show m • gridPoint n m j = 0
  funext i
  simp only [gridPoint, Pi.smul_apply, Pi.zero_apply]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.2 hm).ne']
  exact coe_intCast_eq_zero _
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
