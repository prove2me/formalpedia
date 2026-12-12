-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap50repair.P01.symplectic_fundamental_group
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:08:33.515276+00:00
-- url     : https://prove2.me/submissions/6d985864-78cb-476b-a581-4d8f62b6e0e6

import Definitions.hex_b5.hex_2e.Def_QAlgorithms_Papers_Independent_Gap50repair_P01
import Theorems.hex_34.hex_db.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_symplectic_polar_topology
import Theorems.hex_d2.hex_94.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_complex_linearity_blocks
import Theorems.hex_20.hex_40.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_unitary_circle_special_unitary
import Theorems.hex_56.hex_84.Thm_AlgebraicTopology_fundamentalGroup_circle_equiv_int

open QAlgorithms.Papers.Independent.Gap50repair.P01
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticFundamentalGroup

-- Determinant-compatible splitting as in the proof of Lemma 8.
private abbrev CM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma mul_unitary {n : ℕ} {A B : CM n} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Aᴴ, hA, one_mul, hB]

private lemma det_norm {n : ℕ} (A : ComplexUnitary n) : ‖A.val.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary
    (Matrix.mem_unitaryGroup_iff'.2 A.property))

private def phase {n : ℕ} (i : Fin n) (z : ℂ) : CM n :=
  diagonal fun j => if j = i then z else 1

private lemma continuous_phase {n : ℕ} (i : Fin n) : Continuous (phase i) := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [if_pos h]
    fun_prop
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))

private lemma phase_det {n : ℕ} (i : Fin n) (z : ℂ) : (phase i z).det = z := by
  simp [phase, det_diagonal]

private lemma phase_star {n : ℕ} (i : Fin n) (z : ℂ) : (phase i z)ᴴ = phase i (star z) := by
  rw [phase, diagonal_conjTranspose, phase]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

private lemma phase_mul {n : ℕ} (i : Fin n) (z w : ℂ) :
    phase i z * phase i w = phase i (z * w) := by
  rw [phase, phase, diagonal_mul_diagonal, phase]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

@[simp] private lemma phase_one {n : ℕ} (i : Fin n) : phase i 1 = 1 := by
  simp [phase]

private lemma star_mul_of_norm_one (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  change (starRingEnd ℂ) z * z = 1
  rw [← Complex.normSq_eq_conj_mul_self]
  simp [Complex.normSq_eq_norm_sq, hz]

private lemma phase_unitary {n : ℕ} (i : Fin n) (z : ℂ) (hz : ‖z‖ = 1) :
    (phase i z)ᴴ * phase i z = 1 := by
  rw [phase_star, phase_mul, star_mul_of_norm_one z hz, phase_one]

private def splitPhase {n : ℕ} (i : Fin n) (A : ComplexUnitary n) :
    UnitCircle × SpecialUnitary n :=
  (⟨A.val.det, det_norm A⟩,
    ⟨⟨phase i (star A.val.det) * A.val,
        mul_unitary (phase_unitary i _ (by simpa using det_norm A)) A.property⟩,
      by rw [det_mul, phase_det, star_mul_of_norm_one _ (det_norm A)]⟩)

private def joinPhase {n : ℕ} (i : Fin n) (p : UnitCircle × SpecialUnitary n) : ComplexUnitary n :=
  ⟨phase i p.1.val * p.2.val.val, mul_unitary (phase_unitary i _ p.1.property) p.2.val.property⟩

private def splitHomeomorph {n : ℕ} (i : Fin n) : ComplexUnitary n ≃ₜ UnitCircle × SpecialUnitary n where
  toFun := splitPhase i
  invFun := joinPhase i
  left_inv A := by
    apply Subtype.ext
    change phase i A.val.det * (phase i (star A.val.det) * A.val) = A.val
    rw [← mul_assoc, phase_mul, mul_comm A.val.det, star_mul_of_norm_one _ (det_norm A),
      phase_one, one_mul]
  right_inv p := by
    have hd : (joinPhase i p).val.det = p.1.val := by
      change (phase i p.1.val * p.2.val.val).det = p.1.val
      rw [det_mul, phase_det, p.2.property, mul_one]
    apply Prod.ext
    · exact Subtype.ext hd
    · apply Subtype.ext
      apply Subtype.ext
      change phase i (star ((joinPhase i p).val.det)) * (phase i p.1.val * p.2.val.val) = p.2.val.val
      rw [hd, ← mul_assoc, phase_mul, star_mul_of_norm_one _ p.1.property, phase_one, one_mul]
  continuous_toFun := by
    have hdet : Continuous fun A : ComplexUnitary n => A.val.det :=
      continuous_subtype_val.matrix_det
    refine (hdet.subtype_mk _).prodMk ?_
    exact (((continuous_phase i).comp hdet.star).mul continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    exact (((continuous_phase i).comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private def realify {n : ℕ} (A : CM n) : GroupedRealMatrix n :=
  let R := A.map Complex.re
  let I := A.map Complex.im
  fromBlocks R (-I) I R

private lemma complexAction_realify {n : ℕ} (A : CM n) :
    complexActionMatrix (realify A) = A := by
  ext i j
  change ((A i j).re : ℂ) + Complex.I * ((A i j).im : ℂ) = A i j
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma realify_complexAction {n : ℕ} {A : GroupedRealMatrix n}
    (h : CommutesWithComplexStructure A) : realify (complexActionMatrix A) = A := by
  have blocks := (complex_linearity_blocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁
    A.toBlocks₂₂).1.mp (by rwa [fromBlocks_toBlocks])
  have hr : (complexActionMatrix A).map Complex.re = A.toBlocks₁₁ := by
    ext i j
    simp [complexActionMatrix, toBlocks₁₁, Complex.mul_re]
  have hi : (complexActionMatrix A).map Complex.im = A.toBlocks₂₁ := by
    ext i j
    simp [complexActionMatrix, toBlocks₂₁, Complex.mul_im]
  rw [realify, hr, hi]
  conv_lhs =>
    arg 2
    rw [blocks.2, neg_neg]
  conv_lhs =>
    arg 4
    rw [← blocks.1]
  exact fromBlocks_toBlocks A

private def asRealUnitary {n : ℕ} (A : ComplexUnitary n) : UnitarySpace n :=
  ⟨realify A.val, ⟨(complex_linearity_blocks _ _ _ _).1.mpr ⟨rfl, by simp⟩,
    by rw [complexAction_realify]; exact A.property⟩⟩

private def unitaryHomeomorph (n : ℕ) : UnitarySpace n ≃ₜ ComplexUnitary n where
  toFun A := ⟨complexActionMatrix A.val, A.property.2⟩
  invFun := asRealUnitary
  left_inv A := Subtype.ext (realify_complexAction A.property.1)
  right_inv A := Subtype.ext (complexAction_realify A.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix fun i j => ?_
    change Continuous fun A : UnitarySpace n =>
      (A.val (Sum.inl i) (Sum.inl j) : ℂ) + Complex.I * (A.val (Sum.inr i) (Sum.inl j) : ℂ)
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem _ _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem _ _)))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix fun i j => ?_
    change Continuous fun A : ComplexUnitary n => realify A.val i j
    cases i <;> cases j <;> simp only [realify, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, map_apply, Matrix.neg_apply]
    · exact Complex.continuous_re.comp (continuous_subtype_val.matrix_elem _ _)
    · exact (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem _ _)).neg
    · exact Complex.continuous_im.comp (continuous_subtype_val.matrix_elem _ _)
    · exact Complex.continuous_re.comp (continuous_subtype_val.matrix_elem _ _)

private lemma complexAction_one (n : ℕ) :
    complexActionMatrix (1 : GroupedRealMatrix n) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [complexActionMatrix, one_apply]
  · simp [complexActionMatrix, one_apply, hij]

private def unitaryOne (n : ℕ) : UnitarySpace n :=
  ⟨1, ⟨by simp [CommutesWithComplexStructure], by simp [complexAction_one]⟩⟩

private def symmetricZero (n : ℕ) : SymmetricLieSpace n :=
  ⟨0, by simp [IsSymmetricLie]⟩

private lemma convex_symmetricLie (n : ℕ) : Convex ℝ {S : GroupedRealMatrix n | IsSymmetricLie S} := by
  intro S hS T hT a b _ _ _
  change IsSymmetricLie S at hS
  change IsSymmetricLie T at hT
  change IsSymmetricLie (a • S + b • T)
  refine ⟨by rw [transpose_add, transpose_smul, transpose_smul, hS.1, hT.1], ?_⟩
  rw [transpose_add, transpose_smul, transpose_smul, add_mul, mul_add,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  calc
    _ = a • (Sᵀ * omegaMatrix n + omegaMatrix n * S) +
        b • (Tᵀ * omegaMatrix n + omegaMatrix n * T) := by simp only [smul_add]; abel
    _ = 0 := by rw [hS.2, hT.2]; simp

private instance (n : ℕ) : ContractibleSpace (SymmetricLieSpace n) :=
  (convex_symmetricLie n).contractibleSpace ⟨0, (symmetricZero n).property⟩

private abbrev Factors (n : ℕ) := UnitCircle × SpecialUnitary n × SymmetricLieSpace n

private def unitarySplit {n : ℕ} (i : Fin n) : UnitarySpace n ≃ₜ UnitCircle × SpecialUnitary n :=
  (unitaryHomeomorph n).trans (splitHomeomorph i)

private def productHomeomorph {n : ℕ} (i : Fin n)
    (h : SymplecticSpace n ≃ₜ UnitarySpace n × SymmetricLieSpace n) :
    SymplecticSpace n ≃ₜ Factors n :=
  h.trans (((unitarySplit i).prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc ..))

private lemma polar_inverse_zero {n : ℕ}
    (h : SymplecticSpace n ≃ₜ UnitarySpace n × SymmetricLieSpace n)
    (hh : ∀ A, A.val = (h A).1.val * NormedSpace.exp ((1 / 2 : ℝ) • (h A).2.val))
    (u : UnitarySpace n) : (h.symm (u, symmetricZero n)).val = u.val := by
  simpa [symmetricZero, NormedSpace.exp_zero] using hh (h.symm (u, symmetricZero n))

private lemma symplectic_slice {n : ℕ} (i : Fin n)
    (h : SymplecticSpace n ≃ₜ UnitarySpace n × SymmetricLieSpace n)
    (hh : ∀ A, A.val = (h A).1.val * NormedSpace.exp ((1 / 2 : ℝ) • (h A).2.val))
    (p : UnitCircle × SpecialUnitary n) :
    (let A := (productHomeomorph i h).symm (p.1, p.2, symmetricZero n)
     IsUnitaryReal A.val ∧ complexActionDet A.val = p.1.val) := by
  change IsUnitaryReal (h.symm ((unitarySplit i).symm p, symmetricZero n)).val ∧ _
  change _ ∧ complexActionDet (h.symm ((unitarySplit i).symm p, symmetricZero n)).val = p.1.val
  rw [polar_inverse_zero h hh]
  exact ⟨((unitarySplit i).symm p).property,
    congrArg (fun q : UnitCircle × SpecialUnitary n => q.1.val) ((unitarySplit i).apply_symm_apply p)⟩

private lemma polar_identity {n : ℕ} (i : Fin n)
    (h : SymplecticSpace n ≃ₜ UnitarySpace n × SymmetricLieSpace n)
    (hh : ∀ A, A.val = (h A).1.val * NormedSpace.exp ((1 / 2 : ℝ) • (h A).2.val))
    (e : SymplecticSpace n) (he : e.val = 1) :
    (productHomeomorph i h e).1.val = 1 ∧ (productHomeomorph i h e).2.2 = symmetricZero n := by
  have he' : e = h.symm (unitaryOne n, symmetricZero n) :=
    Subtype.ext (he.trans (polar_inverse_zero h hh (unitaryOne n)).symm)
  rw [he']
  change ((unitarySplit i) (h (h.symm (unitaryOne n, symmetricZero n))).1).1.val = 1 ∧
    (h (h.symm (unitaryOne n, symmetricZero n))).2 = symmetricZero n
  rw [h.apply_symm_apply]
  have hd : complexActionDet (1 : GroupedRealMatrix n) = 1 := by
    simp [complexActionDet, complexAction_one]
  exact ⟨hd, rfl⟩

section InducedMaps

open Path.Homotopic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma mapOfEq_id {x : X} (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) (rfl : (ContinuousMap.id X) x = x) p = p := by
  rw [FundamentalGroup.mapOfEq_apply, Quotient.cast_rfl_rfl]
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective (FundamentalGroup.toPath p)
  exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)

private lemma mapOfEq_comp (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) p =
      FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) := by
  subst y
  subst z
  simpa only [FundamentalGroup.mapOfEq_apply, Quotient.cast_rfl_rfl] using
    (Quotient.map_comp (p := FundamentalGroup.toPath p) (f := f) (g := g))

private lemma mapOfEq_rfl (f : C(X, Y)) (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) p = FundamentalGroup.map f x p :=
  (FundamentalGroup.mapOfEq_apply f rfl p).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

private lemma map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    (FundamentalGroup.map (g.comp f) x : FundamentalGroup X x → _) =
      FundamentalGroup.map g (f x) ∘ FundamentalGroup.map f x := by
  funext p
  exact ((mapOfEq_rfl (g.comp f) x p).symm.trans (mapOfEq_comp f g rfl rfl p)).trans
    (by simp only [mapOfEq_rfl, Function.comp_apply])

private lemma mapOfEq_of_id (f : C(X, X)) (hf : f = ContinuousMap.id X) {x : X}
    (hx : f x = x) (p : FundamentalGroup X x) : FundamentalGroup.mapOfEq f hx p = p := by
  subst f
  exact mapOfEq_id p

private lemma map_homeomorph_bijective (h : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (h : C(X, Y)) x) := by
  let f : C(X, Y) := h
  let g : C(Y, X) := h.symm
  have h₀ : g (f x) = x := h.symm_apply_apply x
  refine Function.bijective_iff_has_inverse.mpr ⟨FundamentalGroup.mapOfEq g h₀, ?_, ?_⟩
  · intro p
    change FundamentalGroup.mapOfEq g h₀ (FundamentalGroup.map f x p) = p
    rw [← mapOfEq_rfl, ← mapOfEq_comp]
    exact mapOfEq_of_id (g.comp f) h.symm_comp_toContinuousMap _ p
  · intro p
    change FundamentalGroup.map f x (FundamentalGroup.mapOfEq g h₀ p) = p
    rw [← mapOfEq_rfl f, ← mapOfEq_comp]
    exact mapOfEq_of_id (f.comp g) h.toContinuousMap_comp_symm _ p

private lemma mapOfEq_bijective_iff (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq f h) ↔
      Function.Bijective (FundamentalGroup.map f x) := by
  subst y
  have heq : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x :=
    MonoidHom.ext (mapOfEq_rfl f x)
  rw [heq]

private lemma map_fst_bijective (x : X) (y : Y) [Subsingleton (FundamentalGroup Y y)] :
    Function.Bijective (FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) (x, y)) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    change projLeft p = projLeft q at hpq
    rw [← prod_projLeft_projRight p, ← prod_projLeft_projRight q, hpq,
      Subsingleton.elim (α := FundamentalGroup Y y) (projRight p) (projRight q)]
  · intro p
    refine ⟨prod p (Quotient.refl y), ?_⟩
    exact projLeft_prod p (Quotient.refl y)

private lemma simplyConnected_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  constructor
  intro p q
  rw [← prod_projLeft_projRight p, ← prod_projLeft_projRight q,
    Subsingleton.elim (projLeft p) (projLeft q), Subsingleton.elim (projRight p) (projRight q)]

private def addCircleHomeomorph : AddCircle (1 : ℝ) ≃ₜ UnitCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    { toFun := fun z => ⟨z, Circle.norm_coe z⟩
      invFun := fun z => ⟨z.val, mem_sphere_zero_iff_norm.mpr z.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

private lemma circle_group (z : UnitCircle) (hz : z.val = 1) :
    Nonempty (FundamentalGroup UnitCircle z ≃* Multiplicative ℤ) := by
  have hbase : addCircleHomeomorph 0 = z := by
    apply Subtype.ext
    change (↑(AddCircle.homeomorphCircle one_ne_zero (0 : AddCircle (1 : ℝ))) : ℂ) = z.val
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero, hz]
    rfl
  rw [← hbase]
  obtain ⟨e⟩ := AlgebraicTopology.fundamentalGroup_circle_equiv_int
  exact ⟨(MulEquiv.ofBijective _ (map_homeomorph_bijective addCircleHomeomorph 0)).symm.trans e⟩

end InducedMaps

section CircleSlice

variable {X C F : Type*} [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace F]

private def slice (y : F) : C(C, C × F) :=
  (ContinuousMap.id C).prodMk (ContinuousMap.const C y)

private lemma map_slice_bijective (z : C) (y : F) [Subsingleton (FundamentalGroup F y)] :
    Function.Bijective (FundamentalGroup.map (slice y : C(C, C × F)) z) := by
  let fst : C(C × F, C) := ContinuousMap.fst
  let inc : C(C, C × F) := slice y
  have hf : Function.Bijective (FundamentalGroup.map fst (inc z)) := map_fst_bijective z y
  apply (hf.of_comp_iff' (FundamentalGroup.map inc z)).mp
  rw [← map_comp]
  change Function.Bijective (FundamentalGroup.map (ContinuousMap.id C) z)
  have hid : ⇑(FundamentalGroup.map (ContinuousMap.id C) z) = id := by
    funext p
    exact (mapOfEq_rfl (ContinuousMap.id C) z p).symm.trans (mapOfEq_id p)
  rw [hid]
  exact Function.bijective_id

private lemma map_bijective_of_slice (H : X ≃ₜ C × F) (x : X)
    [Subsingleton (FundamentalGroup F (H x).2)] (f : C(X, C))
    (hf : ∀ z : C, f (H.symm (z, (H x).2)) = z) :
    Function.Bijective (FundamentalGroup.map f x) := by
  let s : C(C, X) := (H.symm : C(C × F, X)).comp (slice (H x).2)
  let z := (H x).1
  have hs : s z = x := H.symm_apply_apply x
  have hfs : f.comp s = ContinuousMap.id C := ContinuousMap.ext hf
  have hfx : f x = z := (congrArg f hs).symm.trans (hf z)
  have hmap : Function.Bijective (FundamentalGroup.map s z) := by
    rw [show s = (H.symm : C(C × F, X)).comp (slice (H x).2) from rfl, map_comp]
    exact (map_homeomorph_bijective H.symm (z, (H x).2)).comp (map_slice_bijective z (H x).2)
  have hmap' := (mapOfEq_bijective_iff s hs).mpr hmap
  apply (mapOfEq_bijective_iff f hfx).mp
  apply (hmap'.of_comp_iff (FundamentalGroup.mapOfEq f hfx)).mp
  have hc : (FundamentalGroup.mapOfEq f hfx : FundamentalGroup X x → _) ∘
      FundamentalGroup.mapOfEq s hs = id := by
    funext p
    simp only [Function.comp_apply, ← mapOfEq_comp]
    exact mapOfEq_of_id (f.comp s) hfs _ p
  rw [hc]
  exact Function.bijective_id

end CircleSlice

end SymplecticFundamentalGroup

open SymplecticFundamentalGroup in
theorem solution {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (SymplecticSpace n ≃ₜ (UnitCircle × SpecialUnitary n × SymmetricLieSpace n)) ∧
    (∀ e : SymplecticSpace n, e.val = 1 →
      Nonempty (FundamentalGroup (SymplecticSpace n) e ≃* Multiplicative ℤ)) ∧
    (∀ f : C(SymplecticSpace n, UnitCircle),
      (∀ A : SymplecticSpace n, IsUnitaryReal A.val → (f A).val = complexActionDet A.val) →
      ∀ e : SymplecticSpace n, e.val = 1 →
        (f e).val = 1 ∧ Function.Bijective (FundamentalGroup.map f e)) := by
  obtain ⟨polar, hpolar⟩ := (symplectic_polar_topology hn).2
  let i : Fin n := ⟨0, hn⟩
  let H := productHomeomorph i polar
  let : SimplyConnectedSpace (SpecialUnitary n) := (unitary_circle_special_unitary hn).2
  let : SimplyConnectedSpace (SpecialUnitary n × SymmetricLieSpace n) := simplyConnected_prod _ _
  refine ⟨⟨H⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨hCircle, _⟩ := polar_identity i polar hpolar e he
    let h₁ := MulEquiv.ofBijective _ (map_homeomorph_bijective H e)
    have hp : Function.Bijective (FundamentalGroup.map (ContinuousMap.fst :
        C(Factors n, UnitCircle)) (H e)) := map_fst_bijective (H e).1 (H e).2
    let h₂ := MulEquiv.ofBijective _ hp
    obtain ⟨h₃⟩ := circle_group (H e).1 hCircle
    exact ⟨h₁.trans (h₂.trans h₃)⟩
  · intro f hf e he
    have hUnitary : IsUnitaryReal e.val := he.symm ▸ (unitaryOne n).property
    refine ⟨(hf e hUnitary).trans (by simp [he, complexActionDet, complexAction_one]), ?_⟩
    apply map_bijective_of_slice H e f
    intro z
    have hzero : (H e).2.2 = symmetricZero n := (polar_identity i polar hpolar e he).2
    change f (H.symm (z, (H e).2.1, (H e).2.2)) = z
    rw [hzero]
    obtain ⟨hU, hdet⟩ := symplectic_slice i polar hpolar (z, (H e).2.1)
    exact Subtype.ext ((hf _ hU).trans hdet)

end
