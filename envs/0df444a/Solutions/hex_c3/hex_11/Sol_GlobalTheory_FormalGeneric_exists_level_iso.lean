-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.exists_level_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:37.844282+00:00
-- url     : https://prove2.me/submissions/b0a0e880-6a37-4870-bfb7-03834536ae90

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
namespace GlobalTheory.FormalGeneric
theorem _root_.solution {B B' G G' Ge Ge' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {L' : LB G'}
    (hM : M.IsLB) (hM' : M'.IsLB) (hL : L.IsLB) (hL' : L'.IsLB) {Φ : B' ⟶ B} {pG : Ge ⟶ B} {pG' : Ge' ⟶ B'}
    {fG : Ge ⟶ G} {fG' : Ge' ⟶ G'} {h : Ge' ⟶ Ge} (e₁ : pG' ≫ Φ = h ≫ pG) (w : LB.Iso M' (M.pull Φ))
    (we : LB.Iso (L.pull fG) (M.pull pG)) (we' : LB.Iso (L'.pull fG') (M'.pull pG')) (hw : w.IsGen)
    (hwe : we.IsGen) (hwe' : we'.IsGen) :
    ∃ u : LB.Iso (L'.pull fG') ((L.pull fG).pull h),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Ge') (z : Z) (jM : M.ι) (jM' : M'.ι) (jL : L.ι) (jL' : L'.ι),
        Φ (pG' (r z)) ∈ M.U jM → pG' (r z) ∈ M'.U jM' → fG (h (r z)) ∈ L.U jL → fG' (r z) ∈ L'.U jL' →
        Geo.Tor.gw w (r ≫ pG') z jM jM' * Geo.Tor.gw we' r z jM' (fun _ => jL') =
          Geo.Tor.gw we (r ≫ h) z jM (fun _ => jL) * Geo.Tor.gw u r z (fun _ => jL) (fun _ => jL') := by
  rw [isGen_iff] at hw hwe hwe'
  obtain ⟨w₁, T₁⟩ := exists_comp hM' w we' hw hwe' hM (LB.isLB_pull hL' fG')
  have g₁ := T₁.pgen_comp hM' hw hwe'
  obtain ⟨w₂, g₂, e₂⟩ : ∃ w₂ : LB.Iso (L'.pull fG') (M.pull (h ≫ pG)), PGen w₂ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Ge') (z : Z) j k, Geo.Tor.gw w₂ r z j k = Geo.Tor.gw w₁ r z j k := by
    clear T₁
    generalize pG' ≫ Φ = F at e₁ w₁ g₁
    subst e₁
    exact ⟨w₁, g₁, fun _ _ _ _ _ => rfl⟩
  obtain ⟨u, T₂⟩ := exists_cancel hM we w₂ hwe g₂ (LB.isLB_pull hL fG) (LB.isLB_pull hL' fG')
  refine ⟨u, fun Z r z jM jM' jL jL' a₁ a₂ a₃ a₄ => ?_⟩
  have a₅ : pG (h (r z)) ∈ M.U jM := (congrArg (fun q : Ge' ⟶ B => q (r z) ∈ M.U jM) e₁).mp a₁
  exact (T₁ Z r z jM jM' (fun _ => jL') a₁ a₂ (mem_pull.2 a₄)).symm.trans ((e₂ Z r z jM (fun _ => jL')).symm.trans
    (T₂ Z r z jM (fun _ => jL) (fun _ => jL') a₅ (mem_pull.2 a₃) (mem_pull.2 a₄)))
end GlobalTheory.FormalGeneric
