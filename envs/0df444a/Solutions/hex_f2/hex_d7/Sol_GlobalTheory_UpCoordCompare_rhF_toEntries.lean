-- Prove2me | solution 1 for GlobalTheory.UpCoordCompare.rhF_toEntries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:35.998399+00:00
-- url     : https://prove2.me/submissions/25ff31e3-9828-4bad-9319-81f69c039e81

import Mathlib
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ExhaustionFrames
import Definitions.hex_6e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeadingBlockLowerEntriesToBlockCoords
import Theorems.hex_aa.hex_ae.Thm_GlobalTheory_UpCoordCompare_Am_toEntries
import Theorems.hex_39.hex_86.Thm_GlobalTheory_UpCoordCompare_toEntries_mem_OmF_iff
import Theorems.hex_8e.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_mem_OmF_iff
import Theorems.hex_4e.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_norm_of_pos
import Theorems.hex_16.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UpCoordCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.ExhaustionFrames
open scoped Matrix ComplexOrder ContDiff
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.UpCoordCompare
theorem _root_.solution (x0 : Base X) {z : V (nd X)} (hz : z ∈ Om X) :
    rhF X x0.1 (toEntries X z) = rho X z := by
  rw [ExF.rhF_eq_sum X x0.1 x0.2, rho, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := (ExF.mem_OmF_iff X x0.1 x0.2 _).1 ((toEntries_mem_OmF_iff X x0 z).2 hz) τ
  rw [ExF.norm_of_pos h.det_pos, Am_toEntries, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    zDet]
end GlobalTheory.UpCoordCompare
