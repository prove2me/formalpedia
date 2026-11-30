-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.exists_genVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:06.779986+00:00
-- url     : https://prove2.me/submissions/94bac84b-06d3-45d2-9f9a-16fb64e28e08

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_TorusExtChar_fn_ext_val
import Theorems.hex_47.hex_79.Thm_GlobalTheory_TorusExtChar_exists_unit_val
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_8a.hex_99.Thm_GlobalTheory_CubeValues_val_unit_mul
import Theorems.hex_13.hex_01.Thm_GlobalTheory_FrameValue_IsLift_le_iff
import Theorems.hex_26.hex_50.Thm_GlobalTheory_FrameValue_frameProd_ne_zero
import Theorems.hex_5b.hex_88.Thm_GlobalTheory_FrameValue_le_wchart_chartAt
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} {u : HolUnif A L g}
  {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Sp ℂ ⟶ A.left)} {ε : K → ℤ} {φ' : K' → (Sp ℂ ⟶ A.left)} {ε' : K' → ℤ}
namespace GlobalTheory.TorusExtChar
theorem _root_.solution (hL : L.IsLB) (ε : K → ℤ) {z : K → Fin g → ℂ} (hz : IsLift u φ (𝟙 _) z) {c : ℂ} (hc : c ≠ 0) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧ genVal u hL t (𝟙 _) z = c := by
  choose s hs using fun j : K → L.ι => exists_unit_val (L.wchart φ j) (c * frameProd u ε z j)
    fun hj => mul_ne_zero hc (frameProd_ne_zero hz ε hj)
  refine ⟨⟨s⟩, fun j j' => Units.ext (fn_ext_val fun h₃ => ?_), ?_⟩
  · obtain ⟨hj, hj'⟩ := (le_preimage_inf _ _ _).1 h₃
    have e₂ := val_linComb (𝟙 _) valueRules L φ ε j j' hj hj'
    have e₃ : frameProd u ε z j = valAt' (𝟙 _) (L.wchart φ j ⊓ L.wchart φ j') ((L.LinComb φ ε).g j j').val *
        frameProd u ε z j' := by
      refine Eq.trans ?_ (congrArg (· * _) e₂).symm
      simp only [frameProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [u.fr_compat (j k) (j' k) (z k) ((le_preimage_inf _ _ _).2 ⟨(hz.le_iff j).1 hj k, (hz.le_iff j').1 hj' k⟩),
        mul_zpow, hz k]
    refine ((val_res _ valueRules inf_le_left h₃ _).trans (hs j hj)).trans (Eq.trans ?_
      ((val_unit_mul _ valueRules h₃ _ _).trans (congrArg (_ * ·)
        ((val_res _ valueRules inf_le_right h₃ _).trans (hs j' hj')))).symm)
    rw [e₃]
    exact mul_left_comm _ _ _
  · have h := le_wchart_chartAt hL φ (𝟙 _)
    exact (congrArg (· / _) (hs _ h)).trans (mul_div_cancel_right₀ _ (frameProd_ne_zero hz ε h))
end GlobalTheory.TorusExtChar
