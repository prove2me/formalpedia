-- Prove2me | solution 1 for P2M_GlobalTheory_CechHOneInj___pair_f29d427d6bf7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:39:59.137576+00:00
-- url     : https://prove2.me/submissions/2a108c9d-0b58-4795-81ad-cc16938a8a40

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_2f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPrimitiveOfImageCoboundary
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_CechHOneInj_mp_transport0
import Theorems.hex_85.hex_7e.Thm_GlobalTheory_CechHOneInj_mp_transport1
import Theorems.hex_9c.hex_bc.Thm_GlobalTheory_CechHOneInj_ne_eq_ne
import Theorems.hex_98.hex_15.Thm_P2M_GlobalTheory_CechHOneInj_min__pair_59f6f6398066
import Theorems.hex_57.hex_58.Thm_GlobalTheory_CechHOneInj_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_dd.hex_d1.Thm_P2M_GlobalTheory_CechPoset___apply_40f463f33c08
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
open GlobalTheory GlobalTheory.CechHOneInj
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] (F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CechHOneInj
theorem _root_.solution (z : CC F 1) (g : C0 F) (hg : e1 F z = d0 F g) {i j : κ} (h : i < j)
    (hs : ({i, j} : Finset κ).card = 1 + 1) :
    δ F 0 (fun s => g (ne s.1 (card_nonempty s))) ⟨{i, j}, hs⟩ = z ⟨{i, j}, hs⟩ := by
  have hi : i ∈ ({i, j} : Finset κ) := Finset.mem_insert_self _ _
  have hj : j ∈ ({i, j} : Finset κ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have sij : ({i} : Finset κ) ⊆ {i, j} := Finset.singleton_subset_iff.2 hi
  have sji : ({j} : Finset κ) ⊆ {i, j} := Finset.singleton_subset_iff.2 hj
  have ei : ({i, j} : Finset κ).erase i = {j} := Finset.erase_insert (by simp [h.ne])
  have ej : ({i, j} : Finset κ).erase j = {i} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl; exact ⟨h.ne, Or.inl rfl⟩
  have h1 := congrFun (congrFun (congrFun hg (ne {i} (Finset.singleton_nonempty _)))
    (ne {i, j} (Finset.insert_nonempty _ _))) (homOf sij)
  have h2 := congrFun (congrFun (congrFun hg (ne {j} (Finset.singleton_nonempty _)))
    (ne {i, j} (Finset.insert_nonempty _ _))) (homOf sji)
  have mi : mn (ne ({i} : Finset κ) (Finset.singleton_nonempty _)) = i := Finset.min'_singleton i
  have mj : mn (ne ({j} : Finset κ) (Finset.singleton_nonempty _)) = j := Finset.min'_singleton j
  have mij : mn (ne ({i, j} : Finset κ) (Finset.insert_nonempty _ _)) = i := min'_pair h
  rw [orderedCechToCatCochainsOne_apply_valueAtSubset, amitsur_d0_apply, dif_neg (by rw [mi, mij]; exact lt_irrefl i)] at h1
  rw [orderedCechToCatCochainsOne_apply_valueAtSubset, amitsur_d0_apply, dif_pos (by rw [mj, mij]; exact h)] at h2
  have key := mp_transport1 F z
    (s := ⟨{mn (ne {i, j} (Finset.insert_nonempty _ _)), mn (ne {j} (Finset.singleton_nonempty _))},
      Finset.card_pair (by rw [mj, mij]; exact h.ne)⟩) (s' := ⟨{i, j}, hs⟩)
    (Subtype.ext (by simp only [mj, mij])) (homOf (pair_subset (homOf sji))) (𝟙 _)
  rw [mp_id] at key
  have si : GlobalTheory.cubeSign ({i, j} : Finset κ) i = 1 :=
    GlobalTheory.cubeSign_eq_one_of_forall_le (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · exact h.le)
  have sj : GlobalTheory.cubeSign ({i, j} : Finset κ) j = -1 := by
    have := GlobalTheory.cubeSign_erase_of_lt hi h (t := ({i, j} : Finset κ))
    rw [ei, GlobalTheory.cubeSign_singleton] at this
    linarith
  rw [δ_apply, Fintype.sum_eq_add ⟨i, hi⟩ ⟨j, hj⟩ (by simp [h.ne]) (by
    rintro ⟨x, hx⟩ ⟨ha, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl ha
    · exact absurd rfl hb)]
  dsimp only
  have tj := mp_transport0 F g (ne_eq_ne _ (Finset.singleton_nonempty j) ei)
    (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx (⟨{i, j}, hs⟩ : {s : Finset κ // s.card = 1 + 1}) ⟨i, hi⟩)))
      (b := ne {i, j} (Finset.insert_nonempty _ _)) (Finset.erase_subset _ _))
    (homOf (a := ne {j} (Finset.singleton_nonempty j)) (b := ne {i, j} (Finset.insert_nonempty _ _)) sji)
  have ti := mp_transport0 F g (ne_eq_ne _ (Finset.singleton_nonempty i) ej)
    (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx (⟨{i, j}, hs⟩ : {s : Finset κ // s.card = 1 + 1}) ⟨j, hj⟩)))
      (b := ne {i, j} (Finset.insert_nonempty _ _)) (Finset.erase_subset _ _))
    (homOf (a := ne {i} (Finset.singleton_nonempty i)) (b := ne {i, j} (Finset.insert_nonempty _ _)) sij)
  rw [si, sj, one_smul, neg_smul, one_smul]
  linear_combination h2 - h1 + key + tj - ti
end GlobalTheory.CechHOneInj
