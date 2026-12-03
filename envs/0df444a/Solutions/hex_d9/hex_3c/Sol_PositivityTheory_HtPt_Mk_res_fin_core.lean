-- Prove2me | solution 1 for PositivityTheory.HtPt.Mk.res_fin_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:34:32.647263+00:00
-- url     : https://prove2.me/submissions/c3d9fa07-9fde-416b-ab69-51121395dfac

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_8a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHomStatement
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ResFiniteOpenBtOrder
import Theorems.hex_a6.hex_05.Thm_PositivityTheory_HtPt_Mk_sub_eq_top_of
import Theorems.hex_32.hex_08.Thm_PositivityTheory_HtPt_Mk_exists_ind
import Theorems.hex_da.hex_e4.Thm_PositivityTheory_HtPt_Mk_order_ind
import Theorems.hex_7a.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_isAffineOpen_of_fin
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_T_btOrder_comap_hom
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_d3.hex_6e.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_comp
import Theorems.hex_9f.hex_81.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_congr
import Theorems.hex_aa.hex_a0.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_comp
import Theorems.hex_d3.hex_8b.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_congr
import Theorems.hex_9c.hex_7d.Thm_PositivityTheory_HtPt_Twhopf_mem_order
import Theorems.hex_a8.hex_49.Thm_PositivityTheory_HtPt_Twhopf_reg_iff
import Theorems.hex_6d.hex_e4.Thm_PositivityTheory_HtPt_Twhopf_translate_mem
import Theorems.hex_a7.hex_1c.Thm_PositivityTheory_HtPt_Unc_reg_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
variable (hE : type_of% @GlobalTheory.T.exists_base_change_group)
include hE
variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {T : Type} [CommGroup T] [Finite T]
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution (Γ : QFGroup R T) {H : Type} [CommGroup H] [Finite H] (Γ₁ : QFGroup R H) (a : Γ₁.G ⟶ Γ.G)
    (hmul : ∀ (S : Over (Spec (CommRingCat.of R))) (x y : S ⟶ Γ₁.G), (x * y) ≫ a = (x ≫ a) * (y ≫ a))
    (α : H →* T) (hα : ∀ h, Γ₁.pt h ≫ a = Γ.pt (α h)) (hcl : IsClosedImmersion a.left) (U : Γ.G.left.Opens)
    (hU : Γ.IsFinOpenSub U) : Γ₁.IsFinOpenSub (a.left ⁻¹ᵁ U) ∧ resOrder α (Γ.btOrder ⊤) = Γ₁.btOrder ⊤ := by
  let φ : ∀ S : Over (Spec (CommRingCat.of R)), (S ⟶ Γ₁.G) →* (S ⟶ Γ.G) := fun S =>
    MonoidHom.mk' (fun x => x ≫ a) (hmul S)
  have hφ : ∀ S x, φ S x = x ≫ a := fun _ _ => rfl
  have happ : ∀ {S : Over (Spec (CommRingCat.of R))} (x : S ⟶ Γ₁.G) z, (x ≫ a).left z = a.left (x.left z) := by
    intro S x z
    simp
  have h1 : Γ₁.IsFinOpenSub (a.left ⁻¹ᵁ U) := by
    refine ⟨?_, fun x => ?_, fun S x y hx hy z => ?_, fun S x hx z => ?_⟩
    · have := hU.finite
      rw [← Over.w a, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      infer_instance
    · have e : η[Γ₁.G] ≫ a = η[Γ.G] := by
        have := map_one (φ (𝟙_ _))
        rw [hφ] at this
        simpa [Hom.one_def] using this
      change a.left (η[Γ₁.G].left x) ∈ U
      rw [← happ, e]
      exact hU.one x
    · change a.left _ ∈ U
      rw [← happ, hmul]
      exact hU.mul S _ _ (fun z => by rw [happ]; exact hx z) (fun z => by rw [happ]; exact hy z) z
    · change a.left _ ∈ U
      rw [← happ, ← hφ, map_inv, hφ]
      exact hU.inv S _ (fun z => by rw [happ]; exact hx z) z
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact GlobalTheory.T.btOrder_comap_hom R H Γ₁ T Γ a α hα f hf
  · intro g hg
    obtain ⟨K, A, hK, hA, hind, -, hsec⟩ := order_ind hE Γ U hU
    rw [← sub_eq_top_of hE R H Γ₁ _ h1, Twhopf.mem_order] at hg
    have hUa := SubOrder.isAffineOpen_of_fin Γ hU
    have hsurj : Function.Surjective (a.left.app U) := a.left.app_surjective U hUa
    obtain ⟨f, hf, hfg⟩ := exists_ind K A (Twhopf.translate_mem R K A hA) α g (fun h₀ => by
      obtain ⟨s₁, hs₁⟩ := (Twhopf.reg_iff R H Γ₁ _ _).1 (hg h₀)
      obtain ⟨s, rfl⟩ := hsurj s₁
      obtain ⟨b, hb, hbs⟩ := hsec s
      refine ⟨b, hb, fun h hh => IsFractionRing.injective R (FractionRing R) ?_⟩
      have e : (Γ₁.pt h).left ≫ a.left = (Γ.pt (α h)).left := by rw [← Over.comp_left, hα]
      have h2 := (hK _).1 hh
      have h3 : ⊤ ≤ ((Γ₁.pt h).left ≫ a.left) ⁻¹ᵁ U := e ▸ h2
      rw [← hbs ⟨_, hh⟩ h2, ← hs₁ h h3, ← Htat.Pull.valAt_comp _ _ _ h3]
      exact Htat.Pull.valAt_congr e.symm _ _ _ _)
    rw [hind]
    exact ⟨f, hf, funext hfg⟩
end PositivityTheory.HtPt.Mk
