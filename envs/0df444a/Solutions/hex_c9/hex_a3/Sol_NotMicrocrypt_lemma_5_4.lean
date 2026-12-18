-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:20:41.817219+00:00
-- url     : https://prove2.me/submissions/91485bf7-7a50-4cce-8465-6306b10f9cbb

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

open NotMicrocrypt

namespace L54aux

lemma le_of_sq_le (x d : ℝ) (hd : 0 ≤ d) (h : x ^ 2 ≤ d ^ 2) : x ≤ d := by
  have h1 : |x| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hd]
    exact Real.sqrt_le_sqrt h
  exact (le_abs_self x).trans h1

/-- The two-dimensional estimate behind `T(φ, χ) ≤ ‖φ − χ‖` for pure states. -/
lemma alg2 (a a' b b' r d : ℝ) (a0 : 0 ≤ a) (a0' : 0 ≤ a') (b0 : 0 ≤ b) (b0' : 0 ≤ b')
    (h1 : a ^ 2 + a' ^ 2 = 1) (h2 : b ^ 2 + b' ^ 2 = 1)
    (hr : r ≤ a * b + a' * b') (hd : 0 ≤ d) (hd2 : 2 - 2 * r ≤ d ^ 2) : a ^ 2 - b ^ 2 ≤ d := by
  have k1 : (a * b' - a' * b) ^ 2 + (a * b + a' * b') ^ 2 = (a ^ 2 + a' ^ 2) * (b ^ 2 + b' ^ 2) := by
    ring
  have k2 : (a * b' + a' * b) ^ 2 + (a * b - a' * b') ^ 2 = (a ^ 2 + a' ^ 2) * (b ^ 2 + b' ^ 2) := by
    ring
  rw [h1, h2, one_mul] at k1 k2
  have hs : (a * b' + a' * b) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a * b - a' * b')]
  have hdiff : a ^ 2 - b ^ 2 = (a * b' - a' * b) * (a * b' + a' * b) := by
    linear_combination (-a ^ 2) * h2 + b ^ 2 * h1
  have hsq1 : (a ^ 2 - b ^ 2) ^ 2 ≤ (a * b' - a' * b) ^ 2 := by
    rw [hdiff, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hs
  set t := a * b + a' * b' with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (a * b' - a' * b)]
  have hsq2 : (a * b' - a' * b) ^ 2 ≤ 2 - 2 * t := by nlinarith
  apply le_of_sq_le _ _ hd
  linarith

/-! ### Parseval in an orthonormal eigenbasis -/

section parseval

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Coordinates of `f` with respect to an orthonormal basis. -/
noncomputable def cf (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i : X) (f : X → ℂ) : ℂ :=
  ∑ j, star ((b i : X → ℂ) j) * f j

lemma parseval_inner (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f g : X → ℂ) :
    ∑ i, star (cf b i f) * cf b i g = ∑ j, star (f j) * g j := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  rw [show (∑ j, star (f j) * g j) = ∑ x, g x * (starRingEnd ℂ) (f x) by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cf, star_sum, star_mul', star_star]
  congr 1
  all_goals (refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl)

lemma parseval_norm (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f : X → ℂ) :
    ∑ i, ‖cf b i f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  have h := parseval_inner b f f
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

omit [DecidableEq X] in
lemma qf_vmv (u v : X → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = ((‖star v ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  have e : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

end parseval

section td

variable {X Anc : Type} [Fintype X] [DecidableEq X] [Fintype Anc] [DecidableEq Anc]

lemma rho_eq (φ : X × Anc → ℂ) :
    (Matrix.of fun x x' : X => ∑ a : Anc, φ (x, a) * star (φ (x', a))) =
      ∑ a : Anc, Matrix.vecMulVec (fun x => φ (x, a)) (star fun x => φ (x, a)) := by
  ext x x'
  simp [Matrix.vecMulVec_apply, Matrix.sum_apply]

/-- For pure states, the trace distance of the reduced state on `X` to a pure state is at most
the Euclidean distance of the purifications. -/
lemma td_bound (a₀ : Anc) (φ : X × Anc → ℂ) (p : X → ℂ)
    (hφ : ∑ q, ‖φ q‖ ^ 2 = 1) (hp : ∑ x, ‖p x‖ ^ 2 = 1) :
    traceDist (Matrix.of fun x x' : X => ∑ a : Anc, φ (x, a) * star (φ (x', a))) (proj p) ≤
      norm2 (φ - fun q : X × Anc => if q.2 = a₀ then p q.1 else 0) := by
  set ρ := Matrix.of fun x x' : X => ∑ a : Anc, φ (x, a) * star (φ (x', a)) with hρ
  have hρ' := rho_eq φ
  rw [← hρ] at hρ'
  have hH : (ρ - proj p).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [hρ, proj, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply, star_sub,
      star_sum, star_mul', star_star, Pi.star_apply]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_; ring
    · ring
  unfold traceDist
  rw [dif_pos hH]
  set b := hH.eigenvectorBasis with hb
  set lam := hH.eigenvalues with hlam
  set c : X → Anc → ℂ := fun i a => cf b i (fun x => φ (x, a)) with hc
  set dd : X → ℂ := fun i => cf b i p with hdd
  have hcf : ∀ i (u : X → ℂ), star (⇑(b i) : X → ℂ) ⬝ᵥ u = cf b i u := by
    intro i u; rfl
  have hq : ∀ v : X → ℂ, RCLike.re (star v ⬝ᵥ ((ρ - proj p) *ᵥ v)) =
      ∑ a, ‖star v ⬝ᵥ (fun x => φ (x, a))‖ ^ 2 - ‖star v ⬝ᵥ p‖ ^ 2 := by
    intro v
    rw [hρ', proj, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum]
    simp only [qf_vmv]
    simp only [map_sub, map_sum, RCLike.re_to_complex, Complex.ofReal_re]
  have hl : ∀ i, lam i = ∑ a, ‖c i a‖ ^ 2 - ‖dd i‖ ^ 2 := by
    intro i
    rw [hlam, hH.eigenvalues_eq i, hq]
    rfl
  -- Parseval
  have hPd : ∑ i, ‖dd i‖ ^ 2 = 1 := (parseval_norm b p).trans hp
  have hPφ : ∑ i, ∑ a, ‖c i a‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    simp only [hc, parseval_norm]
    rw [← hφ, Fintype.sum_prod_type, Finset.sum_comm]
  -- the positive part
  set S := Finset.univ.filter (fun i => 0 < lam i) with hS
  set Sc := Finset.univ.filter (fun i => ¬ 0 < lam i) with hSc
  have split : ∀ f : X → ℝ, ∑ i ∈ S, f i + ∑ i ∈ Sc, f i = ∑ i, f i := fun f =>
    Finset.sum_filter_add_sum_filter_not _ _ _
  set A := ∑ i ∈ S, ∑ a, ‖c i a‖ ^ 2 with hAdef
  set A' := ∑ i ∈ Sc, ∑ a, ‖c i a‖ ^ 2 with hA'def
  set B := ∑ i ∈ S, ‖dd i‖ ^ 2 with hBdef
  set B' := ∑ i ∈ Sc, ‖dd i‖ ^ 2 with hB'def
  have hAA : A + A' = 1 := by rw [hAdef, hA'def, split, hPφ]
  have hBB : B + B' = 1 := by rw [hBdef, hB'def, split, hPd]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hA0' : 0 ≤ A' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0' : 0 ≤ B' := Finset.sum_nonneg fun i _ => sq_nonneg _
  have htd : (1 / 2) * ∑ i, |lam i| = A - B := by
    have h1 : ∑ i ∈ S, lam i = A - B := by
      rw [hAdef, hBdef, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hl i
    have h0 : ∑ i ∈ S, lam i + ∑ i ∈ Sc, lam i = 0 := by
      rw [split]
      simp only [hl, Finset.sum_sub_distrib, hPφ, hPd, sub_self]
    have habs : ∑ i, |lam i| = ∑ i ∈ S, lam i - ∑ i ∈ Sc, lam i := by
      rw [← split]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => abs_of_pos (Finset.mem_filter.mp hi).2
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
    rw [habs]
    linarith
  rw [htd]
  -- the cross term
  set χ : X × Anc → ℂ := fun q => if q.2 = a₀ then p q.1 else 0 with hχ
  set r := (∑ x, star (φ (x, a₀)) * p x).re with hr
  have hd2 : norm2 (φ - χ) ^ 2 = 2 - 2 * r := by
    unfold norm2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ => sq_nonneg _)]
    have e1 : ∀ q, ‖(φ - χ) q‖ ^ 2 = ‖φ q‖ ^ 2 + ‖χ q‖ ^ 2 - 2 * (star (φ q) * χ q).re := by
      intro q
      rw [Pi.sub_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      congr 2
      rw [Complex.star_def, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.conj_re, Complex.conj_im]
      ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hφ]
    have e2 : ∑ q, ‖χ q‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type, ← hp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [hχ, ha])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [hχ]
    have e3 : ∑ q, (star (φ q) * χ q).re = r := by
      rw [hr, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [hχ, ha])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [hχ]
    rw [e2, ← Finset.mul_sum, e3]
    ring
  have hrb : r ≤ Real.sqrt A * Real.sqrt B + Real.sqrt A' * Real.sqrt B' := by
    have e : (∑ x, star (φ (x, a₀)) * p x) = ∑ i, star (c i a₀) * dd i := by
      rw [hc, hdd]
      exact (parseval_inner b (fun x => φ (x, a₀)) p).symm
    have h1 : r ≤ ∑ i, ‖c i a₀‖ * ‖dd i‖ := by
      rw [hr, e, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (c i a₀) * dd i).re ≤ ‖star (c i a₀) * dd i‖ := Complex.re_le_norm _
        _ = ‖c i a₀‖ * ‖dd i‖ := by rw [norm_mul, norm_star]
    have cs : ∀ T : Finset X, ∑ i ∈ T, ‖c i a₀‖ * ‖dd i‖ ≤
        Real.sqrt (∑ i ∈ T, ∑ a, ‖c i a‖ ^ 2) * Real.sqrt (∑ i ∈ T, ‖dd i‖ ^ 2) := by
      intro T
      refine (Real.sum_mul_le_sqrt_mul_sqrt T (fun i => ‖c i a₀‖) (fun i => ‖dd i‖)).trans ?_
      gcongr with i hi
      exact Finset.single_le_sum (f := fun a => ‖c i a‖ ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a₀)
    rw [← split] at h1
    have := cs S
    have := cs Sc
    linarith
  have hd0 : 0 ≤ norm2 (φ - χ) := Real.sqrt_nonneg _
  have key := alg2 (Real.sqrt A) (Real.sqrt A') (Real.sqrt B) (Real.sqrt B') r (norm2 (φ - χ))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hA0, Real.sq_sqrt hA0', hAA])
    (by rw [Real.sq_sqrt hB0, Real.sq_sqrt hB0', hBB]) hrb hd0 (by rw [hd2])
  rwa [Real.sq_sqrt hA0, Real.sq_sqrt hB0] at key

end td

section phase

lemma phase_bound (z w : ℂ) :
    ‖Complex.exp (-((Complex.arg w : ℂ) * Complex.I)) * z - (‖z‖ : ℂ)‖ ≤ 2 * ‖z - w‖ := by
  set u := Complex.exp (-((Complex.arg w : ℂ) * Complex.I)) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, show -((Complex.arg w : ℂ) * Complex.I) = ((-Complex.arg w : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have huw : u * w = (‖w‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [hu, show Complex.exp (-((Complex.arg w : ℂ) * Complex.I)) * ((‖w‖ : ℂ) *
        Complex.exp ((Complex.arg w : ℂ) * Complex.I)) = (‖w‖ : ℂ) *
        (Complex.exp (-((Complex.arg w : ℂ) * Complex.I) + (Complex.arg w : ℂ) * Complex.I)) by
      rw [Complex.exp_add]; ring]
    simp
  have e : u * z - (‖z‖ : ℂ) = u * (z - w) + ((‖w‖ : ℂ) - (‖z‖ : ℂ)) := by
    rw [mul_sub, huw]; ring
  rw [e]
  calc ‖u * (z - w) + ((‖w‖ : ℂ) - (‖z‖ : ℂ))‖ ≤ ‖u * (z - w)‖ + ‖(‖w‖ : ℂ) - (‖z‖ : ℂ)‖ :=
        norm_add_le _ _
    _ = ‖z - w‖ + |‖w‖ - ‖z‖| := by
        rw [norm_mul, hu1, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖z - w‖ + ‖z - w‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le z w
    _ = 2 * ‖z - w‖ := by ring

end phase

lemma norm2_eq {Y : Type} [Fintype Y] (u : Y → ℂ) : norm2 u = ‖WithLp.toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

end L54aux

open L54aux in
/-- **Lemma 5.4 (Accuracy of reference preparation)**, arXiv:2609.30253v1, p. 19, in the abstract form
of Step 2 (p. 17). -/
theorem solution {X Anc : Type} [Fintype X] [DecidableEq X] [Fintype Anc] [DecidableEq Anc]
    (a₀ : Anc) (ψ : X → ℂ) (hψ : IsUnitVec ψ) (ζ : ℝ) (hζ : 0 < ζ) (at' : X → ℂ)
    (hat : ∀ x, ‖at' x - ψ x‖ ≤ ζ / (16 * Real.sqrt (Fintype.card X)))
    (W : Matrix (X × Anc) (X × Anc) ℂ) (hW : W ∈ Matrix.unitaryGroup (X × Anc) ℂ)
    (hWV : opNorm (W - Matrix.kroneckerMap (· * ·)
      (Matrix.diagonal fun x => Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)))
      (1 : Matrix Anc Anc ℂ)) ≤ ζ / 2) :
    traceDist
      (Matrix.of fun x x' : X => ∑ a : Anc,
        (W *ᵥ fun p : X × Anc => if p.2 = a₀ then ψ p.1 else 0) (x, a) *
          star ((W *ᵥ fun p : X × Anc => if p.2 = a₀ then ψ p.1 else 0) (x', a)))
      (proj (posAmp ψ)) ≤ ζ := by
  set φ0 : X × Anc → ℂ := fun p => if p.2 = a₀ then ψ p.1 else 0 with hφ0
  set V : Matrix (X × Anc) (X × Anc) ℂ := Matrix.kroneckerMap (· * ·)
      (Matrix.diagonal fun x => Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)))
      (1 : Matrix Anc Anc ℂ) with hV
  set χ : X × Anc → ℂ := fun q => if q.2 = a₀ then posAmp ψ q.1 else 0 with hχ
  have sq_dot : ∀ u : X × Anc → ℂ, ∑ q, ‖u q‖ ^ 2 = (star u ⬝ᵥ u).re := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hφ0n : ∑ q, ‖φ0 q‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, ← hψ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [hφ0, ha])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hφ0]
  have hWu : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hφn : ∑ q, ‖(W *ᵥ φ0) q‖ ^ 2 = 1 := by
    rw [sq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hWu, Matrix.one_mulVec, ← sq_dot, hφ0n]
  have hpn : ∑ x, ‖posAmp ψ x‖ ^ 2 = 1 := by
    rw [← hψ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [posAmp]
  refine (td_bound a₀ (W *ᵥ φ0) (posAmp ψ) hφn hpn).trans ?_
  -- the Euclidean distance
  have hsplit : W *ᵥ φ0 - χ = (W - V) *ᵥ φ0 + (V *ᵥ φ0 - χ) := by
    rw [Matrix.sub_mulVec]; abel
  rw [hsplit, norm2_eq, WithLp.toLp_add]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖WithLp.toLp 2 ((W - V) *ᵥ φ0)‖ ≤ ζ / 2 := by
    have hle := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W - V))).le_opNorm
      (WithLp.toLp 2 φ0)
    have hφ0' : ‖WithLp.toLp 2 φ0‖ = 1 := by
      rw [← norm2_eq, norm2, hφ0n, Real.sqrt_one]
    rw [hφ0', mul_one] at hle
    exact hle.trans hWV
  have h2 : ‖WithLp.toLp 2 (V *ᵥ φ0 - χ)‖ ≤ ζ / 8 := by
    rw [← norm2_eq, norm2]
    have hVφ : ∀ x a, (V *ᵥ φ0) (x, a) =
        Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * φ0 (x, a) := by
      intro x a
      simp [hV, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
    have hcoord : ∑ q, ‖(V *ᵥ φ0 - χ) q‖ ^ 2 =
        ∑ x, ‖Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x - (‖ψ x‖ : ℂ)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hz : ∀ a, (V *ᵥ φ0 - χ) (x, a) = if a = a₀ then
          Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x - (‖ψ x‖ : ℂ) else 0 := by
        intro a
        rw [Pi.sub_apply, hVφ]
        by_cases ha : a = a₀
        · simp [hφ0, hχ, ha, posAmp]
        · simp [hφ0, hχ, ha]
      simp only [hz]
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [hcoord]
    have hn : 0 < Fintype.card X := by
      rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
      · exfalso
        have : IsEmpty X := Fintype.card_eq_zero_iff.mp h
        unfold IsUnitVec at hψ
        simp at hψ
      · exact h
    set η := ζ / (16 * Real.sqrt (Fintype.card X)) with hη
    have hterm : ∀ x, ‖Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x -
        (‖ψ x‖ : ℂ)‖ ^ 2 ≤ (2 * η) ^ 2 := by
      intro x
      have hb := phase_bound (ψ x) (at' x)
      have hx : ‖ψ x - at' x‖ ≤ η := by rw [norm_sub_rev]; exact hat x
      have h0 := norm_nonneg (Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x -
        (‖ψ x‖ : ℂ))
      have : ‖Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x - (‖ψ x‖ : ℂ)‖ ≤
          2 * η := hb.trans (by linarith)
      exact pow_le_pow_left₀ h0 this 2
    have hsum : ∑ x, ‖Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x -
        (‖ψ x‖ : ℂ)‖ ^ 2 ≤ (ζ / 8) ^ 2 := by
      refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hη]
      have hs : (0 : ℝ) < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hsq : Real.sqrt (Fintype.card X) ^ 2 = (Fintype.card X : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      field_simp
      rw [hsq]
      ring_nf
      nlinarith [sq_nonneg ζ]
    calc Real.sqrt (∑ x, ‖Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)) * ψ x -
          (‖ψ x‖ : ℂ)‖ ^ 2) ≤ Real.sqrt ((ζ / 8) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = ζ / 8 := Real.sqrt_sq (by linarith)
  linarith
