-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.q_actL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:26:55.462799+00:00
-- url     : https://prove2.me/submissions/ddba5652-e56b-4052-aa2d-8c1e5d2c33f8

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
import Definitions.hex_d7.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OneLeAbsNorm
import Definitions.hex_03.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OfSInvCoe
import Theorems.hex_ea.hex_03.Thm_PositivityTheory_KB_MomentRationality_Ht_ofS_inv_coe
import Theorems.hex_f4.hex_4d.Thm_PositivityTheory_KB_MomentRationality_Ht_mat_one
import Theorems.hex_a8.hex_5a.Thm_PositivityTheory_KB_MomentRationality_Ht_re_quad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution (x : Sp L N) (y : Lat L N) :
    q (actL (ofS L N x) (one L N).1) y = ∑ w, ∑ i, ‖(mt x⁻¹ w *ᵥ toR y w) i‖ ^ 2 := by
  simp only [q, qR]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm : mat (actL (ofS L N x) (one L N).1) w = (mt x⁻¹ w)ᴴ * mt x⁻¹ w := by
    simp only [actL, LinearMap.coe_toContinuousLinearMap', actM, LinearMap.coe_mk, AddHom.coe_mk, mat_mkHS, mat_one, Matrix.mul_one, ofS_inv_coe]
  rw [hm, re_quad]
end PositivityTheory.KB.MomentRationality.Ht
