-- Prove2me | solution 1 for GlobalTheory.CentValHom.exists_valHom_bounded_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:47.116397+00:00
-- url     : https://prove2.me/submissions/4a084ef7-732f-42a5-96f1-3cb8cf768caa

import Mathlib
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
import Theorems.hex_f2.hex_bd.Thm_GlobalTheory_CentValHom_eq_diagonal_of_commute
import Theorems.hex_da.hex_31.Thm_GlobalTheory_CentValHom_exists_eigenbasis
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_d7.hex_90.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_UK_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open Matrix Polynomial ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped Classical
open GlobalTheory GlobalTheory.CentValHom
namespace GlobalTheory.CentValHom
theorem _root_.solution (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hL : FiniteDimensional ℚ_[p] L) (n : ℕ) (N : GL (Fin n) L) (hsep : N.val.charpoly.Separable) :
    ∃ (v : Subgroup.centralizer {N} →* Multiplicative (Fin n → ℤ)) (c : ℝ),
      ∀ z : Subgroup.centralizer {N}, v z = 1 → ∀ i j,
        ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c := by
  set φ : L →+* PadicAlgCl p := algebraMap L (PadicAlgCl p) with hφ
  set χ := N.val.charpoly with hχ
  have hsep' : (χ.map φ).Separable := hsep.map
  set s : Finset (PadicAlgCl p) := (χ.map φ).roots.toFinset with hs_def
  have hs : s.card = n := by
    rw [hs_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep'), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set E : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    L ⊔ IntermediateField.adjoin ℚ_[p] (s : Set (PadicAlgCl p)) with hE_def
  have hE : FiniteDimensional ℚ_[p] E := by
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (s : Set (PadicAlgCl p))) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    infer_instance
  have hLE : L ≤ E := le_sup_left
  set ι : L →+* E := (IntermediateField.inclusion hLE).toRingHom with hι
  have hιφ : ((E.val : E →ₐ[ℚ_[p]] PadicAlgCl p) : E →+* PadicAlgCl p).comp ι = φ := by
    ext x; rfl
  let e : Fin n ≃ s := (s.equivFin.trans (finCongr hs)).symm
  have hmem : ∀ j, ((e j : PadicAlgCl p)) ∈ E := fun j =>
    (le_sup_right : IntermediateField.adjoin ℚ_[p] (s : Set (PadicAlgCl p)) ≤ E)
      (IntermediateField.subset_adjoin _ _ (e j).2)
  let lam : Fin n → E := fun j => ⟨e j, hmem j⟩
  have hlam : Function.Injective lam := by
    intro a b hab
    have h1 := congrArg Subtype.val hab
    exact e.injective (Subtype.ext h1)
  set A : Matrix (Fin n) (Fin n) E := N.val.map ι with hA
  have hroot : ∀ j, A.charpoly.IsRoot (lam j) := by
    intro j
    have h1 : (χ.map φ).IsRoot (e j : PadicAlgCl p) := by
      have h2 : ((e j : s) : PadicAlgCl p) ∈ (χ.map φ).roots.toFinset := (e j).2
      rw [Multiset.mem_toFinset] at h2
      exact (mem_roots hsep'.ne_zero).1 h2
    rw [hA, Matrix.charpoly_map, IsRoot.def]
    apply Subtype.val_injective
    have h3 : (((χ.map ι).eval (lam j) : E) : PadicAlgCl p) =
        ((E.val : E →ₐ[ℚ_[p]] PadicAlgCl p) : E →+* PadicAlgCl p) ((χ.map ι).eval (lam j)) := rfl
    rw [h3, eval_map, hom_eval₂, hιφ, ← eval_map]
    exact h1
  obtain ⟨U, hU, hAU⟩ := exists_eigenbasis A lam hlam hroot
  have hD : diagonal lam = U⁻¹ * A * U := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]

  let W : Subgroup.centralizer {N} → Matrix (Fin n) (Fin n) E :=
    fun z => U⁻¹ * ((z : GL (Fin n) L).val.map ι) * U
  have hcomm : ∀ z : Subgroup.centralizer {N},
      ((z : GL (Fin n) L).val.map ι) * A = A * ((z : GL (Fin n) L).val.map ι) := by
    intro z
    have h1 := Subgroup.mem_centralizer_iff.1 z.2 N (Set.mem_singleton N)
    have h2 : N.val * (z : GL (Fin n) L).val = (z : GL (Fin n) L).val * N.val := by
      rw [← Units.val_mul, ← Units.val_mul, h1]
    rw [hA, ← Matrix.map_mul, ← Matrix.map_mul, h2]
  have hdiag : ∀ z, W z = diagonal (fun i => W z i i) := by
    intro z
    apply eq_diagonal_of_commute lam hlam
    rw [hD]
    simp only [W, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hU, Matrix.mul_nonsing_inv_cancel_left _ _ hU,
      ← Matrix.mul_assoc _ A U, hcomm z, Matrix.mul_assoc]
  have hW1 : W 1 = 1 := by
    simp only [W, OneMemClass.coe_one, Units.val_one]
    rw [Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.mul_one, Matrix.nonsing_inv_mul _ hU]
  have hWmul : ∀ z w, W (z * w) = W z * W w := by
    intro z w
    have h1 : ((z * w : Subgroup.centralizer {N}) : GL (Fin n) L).val =
        (z : GL (Fin n) L).val * (w : GL (Fin n) L).val := rfl
    show U⁻¹ * (((z * w : Subgroup.centralizer {N}) : GL (Fin n) L).val.map ι) * U =
      (U⁻¹ * ((z : GL (Fin n) L).val.map ι) * U) * (U⁻¹ * ((w : GL (Fin n) L).val.map ι) * U)
    rw [h1, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hU]
  let μ : Fin n → (Subgroup.centralizer {N} →* E) := fun j =>
    { toFun := fun z => W z j j
      map_one' := by simp only [hW1, Matrix.one_apply_eq]
      map_mul' := fun z w => by
        show W (z * w) j j = W z j j * W w j j
        rw [hWmul]
        conv_lhs => rw [hdiag z, hdiag w]
        rw [diagonal_mul_diagonal, diagonal_apply_eq] }
  let μu : Fin n → (Subgroup.centralizer {N} →* Eˣ) := fun j => (μ j).toHomUnits
  let v : Subgroup.centralizer {N} →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun z => Multiplicative.ofAdd (fun j => vK p E (μu j z))
      map_one' := by
        simp only [map_one, vK_one]
        rfl
      map_mul' := fun z w => by
        simp only [map_mul, vK_mul]
        rfl }
  refine ⟨v, ∑ i, ∑ k, ∑ j, ‖((U i j : E) : PadicAlgCl p)‖ * ‖((U⁻¹ j k : E) : PadicAlgCl p)‖, ?_⟩
  intro z hz i k
  have hv0 : ∀ j, vK p E (μu j z) = 0 := by
    intro j
    have h1 : (fun j => vK p E (μu j z)) = 0 := ofAdd_eq_one.1 hz
    exact congrFun h1 j
  have hnorm : ∀ j, ‖((W z j j : E) : PadicAlgCl p)‖ = 1 := fun j =>
    (mem_UK_iff p E hE (μu j z)).2 (hv0 j)
  have hz' : (z : GL (Fin n) L).val.map ι = U * diagonal (fun j => W z j j) * U⁻¹ := by
    rw [← hdiag z]
    simp only [W, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hU, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
  have hent : ((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i k : L) : PadicAlgCl p) =
      ((((z : GL (Fin n) L).val.map ι) i k : E) : PadicAlgCl p) := rfl
  rw [hent, hz']
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, IntermediateField.coe_sum, IntermediateField.coe_mul]
  calc _ ≤ ∑ j, ‖((U i j : E) : PadicAlgCl p) * ((W z j j : E) : PadicAlgCl p) *
          ((U⁻¹ j k : E) : PadicAlgCl p)‖ := norm_sum_le _ _
    _ = ∑ j, ‖((U i j : E) : PadicAlgCl p)‖ * ‖((U⁻¹ j k : E) : PadicAlgCl p)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_mul, hnorm j, mul_one]
    _ ≤ ∑ k', ∑ j, ‖((U i j : E) : PadicAlgCl p)‖ * ‖((U⁻¹ j k' : E) : PadicAlgCl p)‖ :=
        Finset.single_le_sum (f := fun k' => ∑ j, ‖((U i j : E) : PadicAlgCl p)‖ *
          ‖((U⁻¹ j k' : E) : PadicAlgCl p)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ k)
    _ ≤ _ :=
        Finset.single_le_sum (f := fun i' => ∑ k', ∑ j, ‖((U i' j : E) : PadicAlgCl p)‖ *
          ‖((U⁻¹ j k' : E) : PadicAlgCl p)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ i)
end GlobalTheory.CentValHom
