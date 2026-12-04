-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.properlyEquivalent_of_mk0_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T19:08:32.322364+00:00
-- url     : https://prove2.me/submissions/0797522b-9546-4a53-8db1-d97afcc93058

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_cd.hex_d9.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_formIdeal
import Theorems.hex_78.hex_c5.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_smul_principal_neg
import Theorems.hex_7d.hex_80.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_comp
import Theorems.hex_7b.hex_e6.Thm_ClassNumberFormula_quadratic_integral_basis
import Theorems.hex_6c.hex_cc.Thm_ClassNumberFormula_norm_pos_of_disc_neg
import Theorems.hex_cc.hex_9e.Thm_ClassNumberFormula_BinaryQuadForm_beta_eq
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula.AuxR

open Polynomial ClassNumberFormula ClassNumberFormula.BinaryQuadForm

section
variable (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]

local notation "𝓚" => AdjoinRoot (X ^ 2 - C (m : ℚ))

/-- Multiplying a `ℤ`-basis of an ideal by `x ≠ 0` gives a basis of `(x) * I`. -/
theorem exists_scaled_basis {I J : Ideal (𝓞 𝓚)} (x : 𝓞 𝓚) (hx : x ≠ 0)
    (hJ : J = Ideal.span {x} * I) (e : Module.Basis (Fin 2) ℤ I) :
    ∃ E : Module.Basis (Fin 2) ℤ J, ∀ i, (E i : 𝓞 𝓚) = x * (e i : 𝓞 𝓚) := by
  subst hJ
  let φ : I →ₗ[ℤ] (Ideal.span {x} * I : Ideal (𝓞 𝓚)) :=
    { toFun := fun z => ⟨x * z, Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) z.2⟩
      map_add' := fun z w => Subtype.ext (by simp [mul_add])
      map_smul' := fun c z => Subtype.ext (by simp; ring) }
  have hinj : Function.Injective φ := by
    intro z w hzw
    have h1 : x * (z : 𝓞 𝓚) = x * (w : 𝓞 𝓚) := congrArg Subtype.val hzw
    exact Subtype.ext (mul_left_cancel₀ hx h1)
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
    exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨e.map (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩), fun i => by rw [Module.Basis.map_apply]; rfl⟩

/-- Coordinates of a scaled family: the determinant is multiplied by the norm. -/
theorem det_scaled (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (x : 𝓞 𝓚) (v w : Fin 2 → 𝓞 𝓚)
    (h : ∀ i, w i = x * v i) :
    Matrix.det (Matrix.of fun i j => b.repr (w j) i)
      = Algebra.norm ℤ x * Matrix.det (Matrix.of fun i j => b.repr (v j) i) := by
  have hM : (Matrix.of fun i j => b.repr (w j) i)
      = Algebra.leftMulMatrix b x * (Matrix.of fun i j => b.repr (v j) i) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h j]
    have h1 := congrFun (Algebra.leftMulMatrix_mulVec_repr b x (v j)) i
    rw [← h1]
    rfl
  rw [hM, Matrix.det_mul, ← Algebra.norm_eq_matrix_det]

/-- The coordinate determinant of a basis of an ideal has absolute value the ideal norm. -/
theorem natAbs_det_coord (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) {J : Ideal (𝓞 𝓚)}
    (E : Module.Basis (Fin 2) ℤ J) :
    (Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i)).natAbs = Ideal.absNorm J := by
  have h := Ideal.natAbs_det_basis_change b J E
  rw [Module.Basis.det_apply] at h
  have hmat : b.toMatrix ((Subtype.val : J → 𝓞 𝓚) ∘ E)
      = Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i := by
    ext i j
    simp [Module.Basis.toMatrix_apply]
  rw [← hmat]
  exact h

/-- Two bases of an ideal with the same nonzero coordinate determinant differ by `SL₂(ℤ)`. -/
theorem exists_SL_of_det_eq (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) {J : Ideal (𝓞 𝓚)}
    (E E' : Module.Basis (Fin 2) ℤ J)
    (hdet : Matrix.det (Matrix.of fun i j => b.repr (E' j : 𝓞 𝓚) i)
      = Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i))
    (h0 : Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i) ≠ 0) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∀ i, (E' i : 𝓞 𝓚) = ∑ j, ((γ : Matrix (Fin 2) (Fin 2) ℤ) j i) • (E j : 𝓞 𝓚) := by
  set T : Matrix (Fin 2) (Fin 2) ℤ := E.toMatrix E' with hTdef
  have hT : ∀ i, (E' i : 𝓞 𝓚) = ∑ j, T j i • (E j : 𝓞 𝓚) := by
    intro i
    have h1 := E.sum_toMatrix_smul_self E' i
    have h2 : (E' i : 𝓞 𝓚) = ((∑ j, E.toMatrix E' j i • E j : J) : 𝓞 𝓚) := by rw [h1]
    rw [h2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [T]
  have hM : (Matrix.of fun i j => b.repr (E' j : 𝓞 𝓚) i)
      = (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i) * T := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hT j]
    simp only [Fin.sum_univ_two, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  have hTdet : T.det = 1 := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, hdet] at h
    have h3 : Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i) * 1
        = Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i) * T.det := by
      rw [mul_one]; exact h
    exact (mul_left_cancel₀ h0 h3).symm
  exact ⟨⟨T, hTdet⟩, hT⟩

/-- `(a, β)` is an oriented `ℤ`-basis of the ideal of a form with `a > 0`. -/
theorem exists_formIdeal_basis (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : 0 < f.a)
    (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚))
    (hb0 : (b 0 : 𝓚) = 1)
    (hb1 : (b 1 : 𝓚) = (if m % 4 = 1 then (1 + AdjoinRoot.root (X ^ 2 - C (m : ℚ))) / 2
      else AdjoinRoot.root (X ^ 2 - C (m : ℚ)))) :
    ∃ e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf),
      (((e 0 : f.formIdeal m hf) : 𝓞 𝓚) : 𝓚) = (f.a : 𝓚) ∧
      (((e 1 : f.formIdeal m hf) : 𝓞 𝓚) : 𝓚) = f.beta m ∧
      BinaryQuadForm.OrientedBasis m b e ∧
      Matrix.det (Matrix.of fun i j => b.repr ((e j : f.formIdeal m hf) : 𝓞 𝓚) i) = f.a := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℤ, f.beta m = (b 1 : 𝓚) + (t : 𝓚) :=
    ⟨_, BinaryQuadForm.beta_eq m f hf b hb0 hb1⟩
  set A : 𝓞 𝓚 := (f.a : 𝓞 𝓚) with hA
  set B : 𝓞 𝓚 := f.betaSub m hf with hB
  have hBK : ((B : 𝓞 𝓚) : 𝓚) = f.beta m := rfl
  -- the quadratic relation
  have hSK : (quadSqrtD m) ^ 2 = (quadDisc m : 𝓚) := quadSqrtD_sq m
  have hdK : (f.b : 𝓚) ^ 2 - 4 * (f.a : 𝓚) * (f.c : 𝓚) = (quadDisc m : 𝓚) := by
    rw [← hf, BinaryQuadForm.disc]; push_cast; ring
  have hβK : (f.beta m) ^ 2 = (f.b : 𝓚) * f.beta m - (f.a : 𝓚) * (f.c : 𝓚) := by
    simp only [BinaryQuadForm.beta]
    linear_combination (1 / 4 : 𝓚) * hSK - (1 / 4 : 𝓚) * hdK
  have hBsq : B ^ 2 = (f.b : 𝓞 𝓚) * B - A * (f.c : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_sub, map_mul, map_intCast, hBK, hA]
    exact hβK
  have hb0' : b 0 = 1 := by
    apply RingOfIntegers.ext
    rw [hb0]; simp
  have hb1' : b 1 = B - (t : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_intCast, hBK, ht]
    ring
  have rA : A = f.a • b 0 := by rw [hb0', hA]; simp
  have rB : B = t • b 0 + b 1 := by rw [hb0', hb1']; simp
  have hAmem : A ∈ f.formIdeal m hf := Ideal.subset_span (by simp [hA])
  have hBmem : B ∈ f.formIdeal m hf := Ideal.subset_span (by simp [hB])
  have ha0 : f.a ≠ 0 := ha.ne'
  have hli : LinearIndependent ℤ (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf) := by
    have hAB : LinearIndependent ℤ (![A, B] : Fin 2 → 𝓞 𝓚) := by
      rw [LinearIndependent.pair_iff]
      intro u w h1
      rw [rA, rB] at h1
      have h2 := congrArg b.repr h1
      have c1 := DFunLike.congr_fun h2 1
      have c0 := DFunLike.congr_fun h2 0
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, map_zero, Finsupp.zero_apply] at c0 c1
      simp at c0 c1
      subst c1
      simp at c0
      exact ⟨by tauto, rfl⟩
    refine LinearIndependent.of_comp ((Submodule.subtype (f.formIdeal m hf)).restrictScalars ℤ) ?_
    have hcomp : (⇑((Submodule.subtype (f.formIdeal m hf)).restrictScalars ℤ)
        ∘ (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf)) = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact hAB
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf)) := by
    rintro ⟨z, hz⟩ -
    obtain ⟨u, w, rfl⟩ := Ideal.mem_span_pair.mp hz
    have hu := b.sum_repr u
    have hw := b.sum_repr w
    rw [Fin.sum_univ_two, hb0', hb1'] at hu hw
    simp only [zsmul_eq_mul, mul_one] at hu hw
    set x1 := b.repr u 0
    set y1 := b.repr u 1
    set x2 := b.repr w 0
    set y2 := b.repr w 1
    have key : (⟨u * A + w * B, hz⟩ : f.formIdeal m hf)
        = (x1 - y1 * t - y2 * f.c) • (⟨A, hAmem⟩ : f.formIdeal m hf)
          + (y1 * f.a + x2 + y2 * (f.b - t)) • (⟨B, hBmem⟩ : f.formIdeal m hf) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul]
      rw [← hu, ← hw]
      push_cast
      rw [hA]
      linear_combination (y2 : 𝓞 𝓚) * hBsq
    rw [key]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf) := Module.Basis.mk hli hsp
  have he0 : ((e 0 : f.formIdeal m hf) : 𝓞 𝓚) = A := by simp [e]
  have he1 : ((e 1 : f.formIdeal m hf) : 𝓞 𝓚) = B := by simp [e]
  have hdet : Matrix.det (Matrix.of fun i j => b.repr ((e j : f.formIdeal m hf) : 𝓞 𝓚) i) = f.a := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, he0, he1]
    rw [rA, rB]
    simp only [map_add, map_smul, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  refine ⟨e, ?_, ?_, ?_, hdet⟩
  · rw [he0, hA]; simp
  · rw [he1]; exact hBK
  · have h1 := natAbs_det_coord m b e
    rw [hdet] at h1
    show Matrix.det (Matrix.of fun i j => b.repr ((e j : f.formIdeal m hf) : 𝓞 𝓚) i) = _
    rw [hdet, ← h1]
    exact (Int.natAbs_of_nonneg ha.le).symm

/-- Scaling by a principal ideal, with the target ideal given up to equality. -/
theorem ofIdealBasis_scaled (hm : quadDisc m < 0) {I J : Ideal (𝓞 𝓚)} (hI : I ≠ 0)
    (e : Module.Basis (Fin 2) ℤ I) (x : 𝓞 𝓚) (hx : x ≠ 0) (hJ : J = Ideal.span {x} * I)
    (E : Module.Basis (Fin 2) ℤ J) (hE : ∀ i, (E i : 𝓞 𝓚) = x * (e i : 𝓞 𝓚)) :
    BinaryQuadForm.ofIdealBasis m E = BinaryQuadForm.ofIdealBasis m e := by
  subst hJ
  exact BinaryQuadForm.ofIdealBasis_smul_principal_neg m hm hI e x hx E hE

end

end ClassNumberFormula.AuxR

open ClassNumberFormula ClassNumberFormula.AuxR in
theorem solution (d : ℤ) (hd : d < 0)
    (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdisc : quadDisc m = d)
    (f g : BinaryQuadForm) (hf : f.disc = d) (hg : g.disc = d)
    (ha : 0 < f.a) (hb : 0 < g.a)
    (hfnz : f.formIdeal m (hdisc ▸ hf) ≠ 0) (hgnz : g.formIdeal m (hdisc ▸ hg) ≠ 0)
    (h : ClassGroup.mk0 ⟨g.formIdeal m (hdisc ▸ hg), mem_nonZeroDivisors_iff_ne_zero.mpr hgnz⟩ =
         ClassGroup.mk0 ⟨f.formIdeal m (hdisc ▸ hf), mem_nonZeroDivisors_iff_ne_zero.mpr hfnz⟩) :
    BinaryQuadForm.ProperlyEquivalent f g := by
  classical
  subst hdisc
  have hmneg : m < 0 := by
    unfold quadDisc at hd
    split_ifs at hd <;> omega
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨ef, hef0, hef1, heforient, hefdet⟩ := exists_formIdeal_basis m f hf ha b hb0 hb1
  obtain ⟨eg, heg0, heg1, hegorient, hegdet⟩ := exists_formIdeal_basis m g hg hb b hb0 hb1
  have hff : BinaryQuadForm.ofIdealBasis m ef = f :=
    BinaryQuadForm.ofIdealBasis_formIdeal m f hf ha b hb0 hb1 ef hef0 hef1 heforient
  have hgg : BinaryQuadForm.ofIdealBasis m eg = g :=
    BinaryQuadForm.ofIdealBasis_formIdeal m g hg hb b hb0 hb1 eg heg0 heg1 hegorient
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hxy' : Ideal.span {x} * g.formIdeal m hg = Ideal.span {y} * f.formIdeal m hf := hxy
  obtain ⟨Eg, hEg⟩ := exists_scaled_basis m x hx rfl eg
  obtain ⟨Ef, hEf⟩ := exists_scaled_basis m y hy hxy' ef
  have hFg : BinaryQuadForm.ofIdealBasis m Eg = g :=
    (ofIdealBasis_scaled m hd hgnz eg x hx rfl Eg hEg).trans hgg
  have hFf : BinaryQuadForm.ofIdealBasis m Ef = f :=
    (ofIdealBasis_scaled m hd hfnz ef y hy hxy' Ef hEf).trans hff
  have dEg := det_scaled m b x (fun i => (eg i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) (fun i => (Eg i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) hEg
  have dEf := det_scaled m b y (fun i => (ef i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) (fun i => (Ef i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) hEf
  rw [hegdet] at dEg
  rw [hefdet] at dEf
  have px : 0 < Algebra.norm ℤ x := norm_pos_of_disc_neg m hmneg hx
  have py : 0 < Algebra.norm ℤ y := norm_pos_of_disc_neg m hmneg hy
  have posg : 0 < Matrix.det (Matrix.of fun i j => b.repr (Eg j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i) := by
    rw [dEg]; exact mul_pos px hb
  have posf : 0 < Matrix.det (Matrix.of fun i j => b.repr (Ef j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i) := by
    rw [dEf]; exact mul_pos py ha
  have ng := natAbs_det_coord m b Eg
  have nf := natAbs_det_coord m b Ef
  have hdeteq : Matrix.det (Matrix.of fun i j => b.repr (Ef j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i)
      = Matrix.det (Matrix.of fun i j => b.repr (Eg j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i) := by
    have : (Matrix.det (Matrix.of fun i j => b.repr (Ef j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i)).natAbs
        = (Matrix.det (Matrix.of fun i j => b.repr (Eg j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i)).natAbs := by rw [ng, nf]
    omega
  obtain ⟨γ, hγ⟩ := exists_SL_of_det_eq m b Eg Ef hdeteq posg.ne'
  have := BinaryQuadForm.ofIdealBasis_comp m b Eg Ef γ hγ
  rwa [hFf, hFg] at this
