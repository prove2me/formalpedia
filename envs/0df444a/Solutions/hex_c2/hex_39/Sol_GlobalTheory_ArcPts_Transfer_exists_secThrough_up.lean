-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.exists_secThrough_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:02.396428+00:00
-- url     : https://prove2.me/submissions/87d9d367-81c4-42ac-8d12-00a65f794862

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConstFam_exists_sec_up
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
  {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) (hψ : ∀ k, φ' k ≫ F = h ≫ φ k) [IsIso h]
    (a : LB.Sec (LB.LinComb L' φ' ε)) : ∃ t, SecThrough w φ' φ ε a t h := by
  obtain rfl : φ = fun k => (inv h ≫ φ' k) ≫ F := funext fun k => by
    rw [Category.assoc, hψ, IsIso.inv_hom_id_assoc]
  obtain ⟨t, ht⟩ := exists_sec_up ((isGen_iff w).1 hw) hL hL' (φ' := fun k => inv h ≫ φ' k)
    (ReciprocityTheory.ChartRestriction.G.DVR.pullSec L' φ' ε a (inv h))
  refine ⟨t, fun Z r z p q hp hq => ?_⟩
  have e : ∀ k, (r ≫ h) ≫ inv h ≫ φ' k = r ≫ φ' k := fun k => by simp
  have hq' : (r ≫ h) z ∈ LB.wchart L' (fun k => inv h ≫ φ' k) q := Set.mem_iInter.2 fun k => by
    show ((r ≫ h) ≫ inv h ≫ φ' k) z ∈ L'.U (q k)
    rw [e]; exact hq k
  have hp' : (r ≫ h) z ∈ LB.wchart L (fun k => (inv h ≫ φ' k) ≫ F) p := Set.mem_iInter.2 fun k => by
    show F (((r ≫ h) ≫ inv h ≫ φ' k) z) ∈ L.U (p k)
    rw [e]; exact hp k
  refine (ht Z (r ≫ h) z p q hp' hq').trans (congrArg₂ (· * ·) ?_ ?_)
  · simp only [pw, e]
  · refine (gs_res _ z _ hq' _).trans ((gs_pull (r ≫ h) (inv h) z _ (Out.wchart_comp_le L' φ' (inv h) q hq') _).trans ?_)
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end GlobalTheory.ArcPts.Transfer
