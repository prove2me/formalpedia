-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_mem
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:38:55.2716+00:00
-- url     : https://prove2.me/submissions/23b228e5-6099-4c23-94ae-0d490e0eb4ca

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula.Aux

open Polynomial

theorem no_rat_sq8 (b : ℚ) : b ^ 2 ≠ 8 := by
  intro h
  have hirr : Irrational (Real.sqrt (8:ℕ)) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨k, hk⟩
    have : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  apply hirr
  refine ⟨|b|, ?_⟩
  have h' : ((8:ℕ):ℝ) = (b:ℝ) ^ 2 := by exact_mod_cast h.symm
  rw [h', Real.sqrt_sq_eq_abs]
  push_cast
  rfl

instance fact8 : Fact (Irreducible (X ^ 2 - C ((8:ℤ) : ℚ))) := ⟨by
  have := X_pow_sub_C_irreducible_of_prime (K := ℚ) Nat.prime_two (a := ((8:ℤ):ℚ))
    (fun b => by push_cast; exact no_rat_sq8 b)
  simpa using this⟩

abbrev K8 := AdjoinRoot (X ^ 2 - C ((8:ℤ) : ℚ))

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) ^ 2 = (8 : K8) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C ((8:ℤ) : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  simp

theorem half_root_integral : IsIntegral ℤ (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2 : K8) := by
  apply IsIntegral.of_pow (n := 2) two_pos
  have : (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2 : K8) ^ 2 = ((2 : ℤ) : K8) := by
    rw [div_pow, root_sq]; push_cast; norm_num
  rw [this]
  exact isIntegral_algebraMap

theorem finrank8 : Module.finrank ℚ K8 = 2 := by
  rw [(AdjoinRoot.powerBasis (Irreducible.ne_zero fact8.out)).finrank]
  simp [AdjoinRoot.powerBasis_dim]

theorem trace_root : Algebra.trace ℚ K8 (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) = 0 := by
  have hne := Irreducible.ne_zero fact8.out
  have := PowerBasis.trace_gen_eq_nextCoeff_minpoly (AdjoinRoot.powerBasis hne)
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hne] at this
  erw [this]
  have hl : (X ^ 2 - C ((8:ℤ) : ℚ)).leadingCoeff = 1 := by
    apply Polynomial.Monic.leadingCoeff
    exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  rw [hl]
  simp [Polynomial.nextCoeff]

theorem trace_const (q : ℚ) : Algebra.trace ℚ K8 (algebraMap ℚ K8 q) = 2 * q := by
  rw [Algebra.trace_algebraMap, finrank8]; simp

theorem discr_v : Algebra.discr ℚ ![(1 : K8), AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2] = 8 := by
  set r := AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) with hr
  have hrr : r / 2 * (r / 2) = algebraMap ℚ K8 2 := by
    have := root_sq; rw [← hr] at this
    calc r / 2 * (r / 2) = r ^ 2 * (1/4) := by ring
      _ = 8 * (1/4) := by rw [this]
      _ = algebraMap ℚ K8 2 := by
        rw [show (8:K8) = algebraMap ℚ K8 8 from (map_ofNat _ 8).symm,
          show (1/4:K8) = algebraMap ℚ K8 (1/4) by rw [map_div₀, map_one, map_ofNat], ← map_mul]
        norm_num
  have t1 : Algebra.trace ℚ K8 1 = 2 := by
    have := trace_const 1; simpa using this
  have t2 : Algebra.trace ℚ K8 (r / 2) = 0 := by
    rw [div_eq_mul_inv, show (2:K8)⁻¹ = algebraMap ℚ K8 (1/2) by simp, mul_comm,
      ← Algebra.smul_def, LinearMap.map_smul, hr, trace_root, smul_zero]
  have t3 : Algebra.trace ℚ K8 (r / 2 * (r / 2)) = 4 := by
    rw [hrr, trace_const]; norm_num
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one]
  rw [t1, t2, t3]; norm_num

theorem root_not_rat (q : ℚ) : AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) ≠ algebraMap ℚ K8 q := by
  intro h
  have h8 := root_sq
  rw [h, ← map_pow] at h8
  have : q ^ 2 = 8 := by
    apply (algebraMap ℚ K8).injective
    rw [h8]; simp
  exact no_rat_sq8 _ this

theorem li_one_root : LinearIndependent ℚ ![(1 : K8), AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp at hst
    exact ⟨hst, rfl⟩
  · exfalso
    apply root_not_rat (-(s / t))
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have htK : algebraMap ℚ K8 t ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ K8).injective]; exact ht
    calc AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))
        = (algebraMap ℚ K8 t)⁻¹ * (algebraMap ℚ K8 t * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ htK, one_mul]
      _ = (algebraMap ℚ K8 t)⁻¹ * (- algebraMap ℚ K8 s) := congrArg (fun z => (algebraMap ℚ K8 t)⁻¹ * z) (eq_neg_of_add_eq_zero_right hst)
      _ = algebraMap ℚ K8 (-(s / t)) := by rw [map_neg, map_div₀]; ring

noncomputable def B8 : Module.Basis (Fin 2) ℚ K8 :=
  basisOfLinearIndependentOfCardEqFinrank li_one_root (by simp [finrank8])

theorem B8_apply (i : Fin 2) : B8 i = ![(1 : K8), AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))] i := by
  simp [B8]

theorem B8_repr (a c : ℚ) (i : Fin 2) :
    B8.repr (a • B8 0 + c • B8 1) i = ![a, c] i := by
  fin_cases i <;> simp [Finsupp.single_apply]

theorem norm8 (p q : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K8 p + algebraMap ℚ K8 q * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)))
      = p ^ 2 - 8 * q ^ 2 := by
  set r := AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) with hr
  have h0 : B8 0 = 1 := by rw [B8_apply]; rfl
  have h1 : B8 1 = r := by rw [B8_apply]; rfl
  have hx : algebraMap ℚ K8 p + algebraMap ℚ K8 q * r = p • B8 0 + q • B8 1 := by
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
  have hxr : (algebraMap ℚ K8 p + algebraMap ℚ K8 q * r) * B8 1 = (8 * q) • B8 0 + p • B8 1 := by
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
    have := root_sq; rw [← hr] at this
    rw [show (algebraMap ℚ K8 p + algebraMap ℚ K8 q * r) * r = algebraMap ℚ K8 p * r + algebraMap ℚ K8 q * r ^ 2 by ring, this]
    simp; ring
  have hx0 : (algebraMap ℚ K8 p + algebraMap ℚ K8 q * r) * B8 0 = p • B8 0 + q • B8 1 := by
    rw [h0, mul_one, hx, h0]
  rw [Algebra.norm_eq_matrix_det B8, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hx0, hxr, B8_repr]
  simp; ring

theorem hx_form (p q : ℚ) : algebraMap ℚ K8 p + algebraMap ℚ K8 q * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))
    = p • B8 0 + q • B8 1 := by
  have h0 : B8 0 = 1 := by rw [B8_apply]; rfl
  have h1 : B8 1 = AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) := by rw [B8_apply]; rfl
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl

theorem coords (z : K8) : z = algebraMap ℚ K8 (B8.repr z 0)
    + algebraMap ℚ K8 (B8.repr z 1) * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) := by
  rw [hx_form]
  conv_lhs => rw [← B8.sum_repr z]
  rw [Fin.sum_univ_two]

theorem coord_eq {a c a' c' : ℚ}
    (h : algebraMap ℚ K8 a + algebraMap ℚ K8 c * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))
      = algebraMap ℚ K8 a' + algebraMap ℚ K8 c' * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) :
    a = a' ∧ c = c' := by
  rw [hx_form, hx_form] at h
  have h0 := congrArg (fun z => B8.repr z 0) h
  have h1 := congrArg (fun z => B8.repr z 1) h
  simp only [B8_repr] at h0 h1
  exact ⟨h0, h1⟩

end ClassNumberFormula.Aux

open ClassNumberFormula ClassNumberFormula.Aux in
theorem aux_disc : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (he : BinaryQuadForm.OrientedBasis m b e),
    (BinaryQuadForm.ofIdealBasis m e).disc = quadDisc m) := by
  intro H
  have hrank : Module.finrank ℤ (𝓞 K8) = 2 := by
    rw [RingOfIntegers.rank, finrank8]
  let b0 : Module.Basis (Fin 2) ℤ (𝓞 K8) := Module.finBasisOfFinrankEq ℤ (𝓞 K8) hrank
  let E : (⊤ : Ideal (𝓞 K8)) ≃ₗ[ℤ] 𝓞 K8 :=
    (Submodule.topEquiv : (⊤ : Submodule (𝓞 K8) (𝓞 K8)) ≃ₗ[𝓞 K8] 𝓞 K8).restrictScalars ℤ
  let e : Module.Basis (Fin 2) ℤ (⊤ : Ideal (𝓞 K8)) := b0.map E.symm
  have heq : ∀ i, ((e i : 𝓞 K8)) = b0 i := fun i => rfl
  have hI : (⊤ : Ideal (𝓞 K8)) ≠ 0 := by simp
  have he : BinaryQuadForm.OrientedBasis 8 b0 e := by
    unfold BinaryQuadForm.OrientedBasis
    simp only [heq, Module.Basis.repr_self, Ideal.absNorm_top, Nat.cast_one]
    rw [show (fun i j : Fin 2 => ((Finsupp.single j (1:ℤ)) i : ℤ)) = (1 : Matrix (Fin 2) (Fin 2) ℤ) from by
      ext i j; simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]]
    exact Matrix.det_one
  have h := H 8 b0 hI e he
  simp only [BinaryQuadForm.disc, BinaryQuadForm.ofIdealBasis, heq, Ideal.absNorm_top, Nat.cast_one,
    Int.ediv_one] at h
  have hq : quadDisc 8 = 32 := by simp [quadDisc]
  rw [hq] at h
  set r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C ((8:ℤ) : ℚ)) with hrdef
  -- coordinates of b0 0, b0 1
  set p0 := B8.repr ((b0 0 : 𝓞 K8) : K8) 0
  set q0 := B8.repr ((b0 0 : 𝓞 K8) : K8) 1
  set p1 := B8.repr ((b0 1 : 𝓞 K8) : K8) 0
  set q1 := B8.repr ((b0 1 : 𝓞 K8) : K8) 1
  have hu := coords ((b0 0 : 𝓞 K8) : K8)
  have hv := coords ((b0 1 : 𝓞 K8) : K8)
  have Nu : (Algebra.norm ℤ (b0 0 : 𝓞 K8) : ℚ) = p0 ^ 2 - 8 * q0 ^ 2 := by
    rw [Algebra.coe_norm_int, hu, norm8]
  have Nv : (Algebra.norm ℤ (b0 1 : 𝓞 K8) : ℚ) = p1 ^ 2 - 8 * q1 ^ 2 := by
    rw [Algebra.coe_norm_int, hv, norm8]
  have Nuv : (Algebra.norm ℤ ((b0 0 : 𝓞 K8) + b0 1) : ℚ) = (p0 + p1) ^ 2 - 8 * (q0 + q1) ^ 2 := by
    rw [Algebra.coe_norm_int, show (((b0 0 : 𝓞 K8) + b0 1 : 𝓞 K8) : K8) = ((b0 0 : 𝓞 K8) : K8) + ((b0 1 : 𝓞 K8) : K8) from rfl]
    rw [hu, hv, ← norm8]
    congr 1
    simp only [map_add]; ring
  have hQ := congrArg (fun z : ℤ => (z : ℚ)) h
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hQ
  rw [Nu, Nv, Nuv] at hQ
  have hD : (p0 * q1 - p1 * q0) ^ 2 = 1 := by nlinarith [hQ]
  -- express 1 and s in b0
  let s : 𝓞 K8 := ⟨r / 2, half_root_integral⟩
  have rep : ∀ w : 𝓞 K8, (w : K8) = ((b0.repr w 0 : ℤ) : K8) * ((b0 0 : 𝓞 K8) : K8)
      + ((b0.repr w 1 : ℤ) : K8) * ((b0 1 : 𝓞 K8) : K8) := by
    intro w
    have := congrArg (fun z : 𝓞 K8 => (z : K8)) (b0.sum_repr w)
    simp only [Fin.sum_univ_two, map_add, map_zsmul] at this
    rw [← this, zsmul_eq_mul, zsmul_eq_mul]
  have r1 := rep 1
  have rs := rep s
  set M00 := b0.repr 1 0
  set M10 := b0.repr 1 1
  set M01 := b0.repr s 0
  set M11 := b0.repr s 1
  rw [hu, hv] at r1 rs
  have c1 : (1 : ℚ) = M00 * p0 + M10 * p1 ∧ (0 : ℚ) = M00 * q0 + M10 * q1 := by
    apply coord_eq
    rw [show ((1 : 𝓞 K8) : K8) = 1 from rfl] at r1
    rw [map_one, map_zero, zero_mul, add_zero]
    rw [r1]
    simp only [map_add, map_mul, map_intCast]; ring
  have cs : (0 : ℚ) = M01 * p0 + M11 * p1 ∧ (1/2 : ℚ) = M01 * q0 + M11 * q1 := by
    apply coord_eq
    rw [show ((s : 𝓞 K8) : K8) = r / 2 from rfl] at rs
    rw [map_zero, zero_add, show algebraMap ℚ K8 (1/2) * r = r / 2 by rw [map_div₀, map_one, map_ofNat]; ring]
    rw [rs]
    simp only [map_add, map_mul, map_intCast]; ring
  have hdet : ((M00 * M11 - M10 * M01 : ℤ) : ℚ) * (p0 * q1 - p1 * q0) = 1 / 2 := by
    push_cast
    linear_combination (-((M01:ℚ) * q0 + M11 * q1)) * c1.1 - cs.2 + ((M01:ℚ) * p0 + M11 * p1) * c1.2
  have h4 : ((M00 * M11 - M10 * M01 : ℤ) : ℚ) ^ 2 = 1 / 4 := by
    have := congrArg (fun z => z ^ 2) hdet
    simp only [mul_pow, hD, mul_one] at this
    rw [this]; norm_num
  have h5 : (4 * (M00 * M11 - M10 * M01) ^ 2 : ℤ) = 1 := by
    have : ((4 * (M00 * M11 - M10 * M01) ^ 2 : ℤ) : ℚ) = 1 := by
      rw [Int.cast_mul, Int.cast_pow, h4]; norm_num
    exact_mod_cast this
  omega

open ClassNumberFormula ClassNumberFormula.Aux in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (he : BinaryQuadForm.OrientedBasis m b e),
    (BinaryQuadForm.ofIdealBasis m e).disc = quadDisc m ∧
      (quadDisc m < 0 → 0 < (BinaryQuadForm.ofIdealBasis m e).a)) := by
  intro H
  exact aux_disc (fun m _ b I hI e he => (H m b hI e he).1)
