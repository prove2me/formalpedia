-- Prove2me | solution 1 for GlobalTheory.FlatNorm.exists_norm_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:39:39.636729+00:00
-- url     : https://prove2.me/submissions/6f5f21e8-2ba8-447e-b37c-806ec2ffb980

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecOnBasicOpenLocalization
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Theorems.hex_cc.hex_b1.Thm_GlobalTheory_FlatNorm_resG_norm
import Theorems.hex_36.hex_c7.Thm_GlobalTheory_FlatNorm_mem_basicOpen_norm
import Theorems.hex_50.hex_12.Thm_GlobalTheory_FlatNorm_germAt_smul
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_21.hex_f0.Thm_GlobalTheory_FlatNorm_Generates_smul_injective
import Theorems.hex_d2.hex_33.Thm_GlobalTheory_FlatNorm_Generates_exists_smul
import Theorems.hex_af.hex_96.Thm_GlobalTheory_FlatNorm_Generates_exists_unit_smul
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_FlatNorm_exists_generates
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatNorm
open TopologicalSpace GlobalTheory.LB GlobalTheory.LBGerm
namespace GlobalTheory.FlatNorm
theorem _root_.solution : ∀ (X X' : Scheme.{0}) [IsLocallyNoetherian X] (π : X' ⟶ X) [IsFinite π] [Flat π] (L : LB X') (s : LB.Sec L), L.IsLB → ∃ (N : LB X) (n : LB.Sec N), N.IsLB ∧ ∀ x : X, x ∈ nonzeroLocus n ↔ ∀ y : X', π y = x → y ∈ nonzeroLocus s := by
  intro X Y _ π _ _ L s hL
  choose V t hx ht using exists_generates π hL
  choose c hc using fun a b : X => Generates.exists_unit_smul hL
    ((ht a).restrict (π.preimage_mono (inf_le_left : V a ⊓ V b ≤ V a)))
    ((ht b).restrict (π.preimage_mono (inf_le_right : V a ⊓ V b ≤ V b)))
  choose f hf using fun a : X => (ht a).exists_smul hL (ofSec s _)
  have hc' (a b : X) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b) :
      rs Y (π.preimage_mono (le_inf ha hb)) (c a b).val • SecOn.restrict L (π.preimage_mono ha) (t a) =
        SecOn.restrict L (π.preimage_mono hb) (t b) := by
    have e := congrArg (SecOn.restrict L (π.preimage_mono (le_inf ha hb))) (hc a b)
    rwa [map_smulₛₗ, SecOn.restrict_restrict, SecOn.restrict_restrict] at e
  have hf' (a : X) {W : X.Opens} (ha : W ≤ V a) :
      rs Y (π.preimage_mono ha) (f a) • SecOn.restrict L (π.preimage_mono ha) (t a) = ofSec s _ := by
    have e := congrArg (SecOn.restrict L (π.preimage_mono ha)) (hf a)
    rwa [map_smulₛₗ, SecOn.restrict_ofSec] at e
  refine ⟨⟨X, V, fun a b => Units.map (norm π _) (c a b)⟩, ⟨fun a => norm π _ (f a), fun a b => ?_⟩,
    ⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩, fun a => Units.ext ?_, fun a b d => Units.ext ?_⟩,
    fun x => ?_⟩
  · change resG X (inf_le_left : V a ⊓ V b ≤ V a) (norm π _ (f a)) =
      norm π (V a ⊓ V b) (c a b).val * resG X (inf_le_right : V a ⊓ V b ≤ V b) (norm π _ (f b))
    rw [resG_norm, resG_norm, ← map_mul]
    congr 1
    refine ((ht a).restrict (π.preimage_mono (inf_le_left : V a ⊓ V b ≤ V a))).smul_injective hL ?_
    rw [hf' a inf_le_left, _root_.mul_comm, mul_smul, hc, hf' b inf_le_right]
  · change resG X (le_inf le_rfl le_rfl : V a ≤ V a ⊓ V a) (norm π (V a ⊓ V a) (c a a).val) = 1
    rw [resG_norm, ← map_one (norm π (V a))]
    congr 1
    refine ((ht a).restrict le_rfl).smul_injective hL ?_
    rw [one_smul]
    exact hc' a a le_rfl le_rfl
  · have la : V a ⊓ V b ⊓ V d ≤ V a := inf_le_left.trans inf_le_left
    have lb : V a ⊓ V b ⊓ V d ≤ V b := inf_le_left.trans inf_le_right
    have ld : V a ⊓ V b ⊓ V d ≤ V d := inf_le_right
    change resG X (le_inf la lb) (norm π (V a ⊓ V b) (c a b).val) *
      resG X (le_inf lb ld) (norm π (V b ⊓ V d) (c b d).val) =
      resG X (le_inf la ld) (norm π (V a ⊓ V d) (c a d).val)
    rw [resG_norm, resG_norm, resG_norm, ← map_mul]
    congr 1
    refine ((ht a).restrict (π.preimage_mono la)).smul_injective hL ?_
    rw [_root_.mul_comm, mul_smul, hc' a b la lb, hc' b d lb ld, hc' a d la ld]
  · refine (mem_nonzeroLocus_iff_basicOpen _ (k := x) (hx x)).trans
      ((mem_basicOpen_norm π (f x) (hx x)).trans (forall₂_congr fun y hy => ?_))
    obtain ⟨i, hi⟩ := exists_chart hL y
    have hy' : y ∈ π ⁻¹ᵁ V x ⊓ L.U i := ⟨show π y ∈ V x from hy ▸ hx x, hi⟩
    have e := congrArg (germAt i y hy') (hf x)
    have e' : germAt i y hy' (ofSec s (π ⁻¹ᵁ V x)) = gs (𝟙 Y) y _ (s.f i) := gs_res (𝟙 Y) y inf_le_right hy' _
    have u : IsUnit (germAt i y hy' (t x)) := by
      change IsUnit (gs (𝟙 Y) y _ (coord (t x) i))
      rw [gs_eq (𝟙 Y) y _ hy']
      exact ((ht x i).map _).map _
    rw [mem_nonzeroLocus_iff_isUnit s hi, ← e', ← e, germAt_smul, IsUnit.mul_iff, and_iff_left u]
    exact (isUnit_gs_iff (𝟙 Y) y _ hy'.1 _).symm
end GlobalTheory.FlatNorm
