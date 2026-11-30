-- Prove2me | solution 1 for LCAntiConc.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T11:22:06.103479+00:00
-- url     : https://prove2.me/submissions/223d43b5-d56c-45a9-a8de-6b5d01dcf5fd

import Mathlib
import Definitions.hex_3b.hex_f4.Def_LCAntiConc_IsPseudoExp
import Definitions.hex_07.hex_d1.Def_LCAntiConc_IsPartition
import Definitions.hex_06.hex_cc.Def_LCAntiConc_pCov
import Definitions.hex_32.hex_32.Def_LiqPremiaEq_opNorm

section -- PointFunctional


open MvPolynomial

namespace LCAntiConc.Quadratic

noncomputable def pointFunctional {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval x).toLinearMap

@[simp] theorem pointFunctional_apply {n : ℕ} (x : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    pointFunctional x f = MvPolynomial.eval x f := rfl

theorem point_pseudoexp {n D : ℕ} (x : Fin n → ℝ) (hSphere : ∑ j, (x j) ^ 2 = 1)
    (hD : Even D) : IsPseudoExp D (pointFunctional x) := by
  refine ⟨hD, by simp, ?_, ?_⟩
  · intro p _
    simp only [pointFunctional_apply, map_pow]
    positivity
  · intro p _
    have hz : MvPolynomial.eval x (sphereConstraint n) = 0 := by
      simp [sphereConstraint, hSphere]
    simp [hz]

theorem point_covariance {n : ℕ} (x : Fin n → ℝ) : pCov (pointFunctional x) = 0 := by
  ext i j
  simp [pCov]

theorem point_covariance_opNorm {n : ℕ} (x : Fin n → ℝ) :
    LiqPremiaEq.opNorm (pCov (pointFunctional x)) = 0 := by
  rw [point_covariance]
  simp [LiqPremiaEq.opNorm]

noncomputable def mixtureFunctional {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (x : ι → Fin n → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  ∑ i, p i • pointFunctional (x i)

@[simp] theorem mixtureFunctional_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (x : ι → Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    mixtureFunctional p x f = ∑ i, p i * pointFunctional (x i) f := by
  simp [mixtureFunctional, LinearMap.sum_apply, smul_eq_mul]

end LCAntiConc.Quadratic

end

section -- QuadraticMoments


open scoped BigOperators
open MvPolynomial

namespace LCAntiConc.Quadratic

variable {n D : ℕ} {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}

/-- The covariance entries are the second moments minus the products of the means. -/
theorem pCov_apply (hOne : L 1 = 1) (i j : Fin n) :
    pCov L i j = L (X i * X j) - L (X i) * L (X j) := by
  change L ((X i - C (L (X i))) * (X j - C (L (X j)))) = _
  simp only [sub_mul, mul_sub, map_sub]
  rw [mul_comm (X i) (C (L (X j)))]
  simp only [C_mul', map_smul, smul_eq_mul]
  rw [C_eq_smul_one, map_smul, hOne]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Applying pseudo-positivity to a centered linear polynomial proves covariance positivity. -/
theorem cov_posSemidef (hL : IsPseudoExp D L) (hD : 2 ≤ D) : (pCov L).PosSemidef := by
  classical
  let z (i : Fin n) : MvPolynomial (Fin n) ℝ := X i - C (L (X i))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    rw [star_trivial]
    change L (z j * z i) = L (z i * z j)
    rw [mul_comm]
  · intro x
    let q : MvPolynomial (Fin n) ℝ := ∑ i, x i • z i
    have hdegree : q.totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro i _
      refine (totalDegree_smul_le _ _).trans ?_
      exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X i)
    have hpos := hL.2.2.1 q (by omega)
    suffices hform : L (q ^ 2) = dotProduct (star x) ((pCov L).mulVec x) by
      rw [← hform]
      exact hpos
    simp only [q, pow_two]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change L ((x i • z i) * (x j • z j)) = x i * (L (z i * z j) * x j)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

/-- The sphere constraint fixes the total second moment to one. -/
theorem cov_trace (hL : IsPseudoExp D L) (hD : 2 ≤ D) :
    (pCov L).trace = 1 - ∑ i, (L (X i)) ^ 2 := by
  have hsphere := hL.2.2.2 (1 : MvPolynomial (Fin n) ℝ) (by simpa using hD)
  simp only [mul_one, sphereConstraint, map_sub, map_sum, hL.2.1, sub_eq_zero] at hsphere
  simp only [Matrix.trace, Matrix.diag_apply, pCov_apply hL.2.1, ← pow_two,
    Finset.sum_sub_distrib, hsphere]

/-- Linear functionals agreeing on the first two moments agree on every quadratic polynomial. -/
theorem agree_of_totalDegree_le_two {σ : Type*}
    {A B : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hOne : A 1 = B 1) (hX : ∀ i, A (X i) = B (X i))
    (hXX : ∀ i j, A (X i * X j) = B (X i * X j))
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) :
    A p = B p := by
  classical
  nth_rw 1 2 [p.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcard : (Finsupp.toMultiset m).card ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hm).trans hp
  have hCases :
      (Finsupp.toMultiset m).card = 0 ∨
      (Finsupp.toMultiset m).card = 1 ∨
      (Finsupp.toMultiset m).card = 2 := by omega
  have hunit : A (monomial m 1) = B (monomial m 1) := by
    rcases hCases with h | h | h
    · have hm0 : m = 0 := by
        simpa only [Multiset.toFinsupp_zero] using
          (Finsupp.toMultiset_eq_iff.mp (Multiset.card_eq_zero.mp h))
      simpa only [hm0, ← one_def] using hOne
    · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp h
      have hmi : m = Finsupp.single i 1 := by
        simpa only [Multiset.toFinsupp_singleton] using Finsupp.toMultiset_eq_iff.mp hi
      rw [hmi]
      exact hX i
    · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp h
      change Finsupp.toMultiset m = i ::ₘ ({j} : Multiset σ) at hij
      rw [← Multiset.singleton_add] at hij
      have hmij : m = Finsupp.single i 1 + Finsupp.single j 1 := by
        simpa only [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton] using
          Finsupp.toMultiset_eq_iff.mp hij
      have hmon : (monomial m 1 : MvPolynomial σ ℝ) = X i * X j := by
        rw [hmij, monomial_single_add, pow_one, ← X_pow_eq_monomial, pow_one]
      rw [hmon]
      exact hXX i j
  have hscale : coeff m p • (monomial m 1 : MvPolynomial σ ℝ) =
      monomial m (coeff m p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [← hscale, map_smul, map_smul, hunit]

end LCAntiConc.Quadratic

end

section -- SphereMixture


open scoped BigOperators
open Matrix

namespace LCAntiConc.Quadratic

private theorem two_sphere_points {n : ℕ} (m b : Fin n → ℝ) (d : ℝ)
    (hd : 0 < d) (hm : d = 1 - ∑ j, (m j)^2) (hb : ∑ j, (b j)^2 = 1) :
    ∃ (w : Fin 2 → ℝ) (y : Fin 2 → Fin n → ℝ),
      (∀ s, 0 < w s) ∧ (∑ s, w s = 1) ∧
      (∀ s, ∑ j, (y s j)^2 = 1) ∧
      (∀ j, ∑ s, w s * y s j = m j) ∧
      (∀ j k, ∑ s, w s * (y s j * y s k) = d * (b j * b k) + m j * m k) := by
  let a : ℝ := ∑ j, m j * b j
  let q := Real.sqrt (a^2 + d)
  let u := q - a
  let v := -q - a
  have hq : q^2 = a^2 + d := Real.sq_sqrt (by positivity)
  have ha : a^2 < a^2 + d := lt_add_of_pos_right _ hd
  have hu : 0 < u := sub_pos.mpr (Real.lt_sqrt_of_sq_lt ha)
  have hv : v < 0 := sub_neg.mpr (Real.neg_sqrt_lt_of_sq_lt ha)
  have huv : 0 < u - v := sub_pos.mpr (hv.trans hu)
  have huv0 := ne_of_gt huv
  have huq : u^2 + 2*a*u = d := by dsimp [u]; nlinarith only [hq]
  have hvq : v^2 + 2*a*v = d := by dsimp [v]; nlinarith only [hq]
  have huvq : u*v = -d := by dsimp [u, v]; nlinarith only [hq]
  let r := -v / (u-v)
  let z := u / (u-v)
  have hr : 0 < r := div_pos (neg_pos.mpr hv) huv
  have hz : 0 < z := div_pos hu huv
  have hw : r + z = 1 := by dsimp [r,z]; field_simp; ring
  have hfirst : r*u + z*v = 0 := by dsimp [r,z]; field_simp; ring
  have hsecond : r*u^2 + z*v^2 = d := by
    calc
      r*u^2 + z*v^2 = -(u*v) := by dsimp [r,z]; field_simp; ring
      _ = d := by rw [huvq, neg_neg]
  have hunit (t : ℝ) (ht : t^2 + 2*a*t = d) :
      ∑ j, (m j + t*b j)^2 = 1 := by
    calc
      (∑ j, (m j + t*b j)^2) =
          (∑ j, (m j)^2) + (2*t)*(∑ j, m j * b j) + t^2*(∑ j, (b j)^2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 1 := by rw [hb, mul_one]; change _ + (2*t)*a + t^2 = 1; nlinarith only [hm, ht]
  refine ⟨![r,z], ![fun j => m j + u*b j, fun j => m j + v*b j],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · simpa using hr
    · simpa using hz
  · simpa [Fin.sum_univ_two] using hw
  · intro s
    fin_cases s
    · simpa using hunit u huq
    · simpa using hunit v hvq
  · intro j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      r*(m j + u*b j) + z*(m j + v*b j) =
          (r+z)*m j + (r*u+z*v)*b j := by ring
      _ = m j := by rw [hw, hfirst, one_mul, zero_mul, add_zero]
  · intro j k
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      r*((m j + u*b j)*(m k + u*b k)) + z*((m j + v*b j)*(m k + v*b k)) =
          (r+z)*(m j*m k) + (r*u+z*v)*(m j*b k + b j*m k) +
          (r*u^2+z*v^2)*(b j*b k) := by ring
      _ = d*(b j*b k) + m j*m k := by rw [hw, hfirst, hsecond]; ring

private theorem psd_spectral_coordinates {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) :
    ∃ (l : Fin n → ℝ) (b : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ l i) ∧ (∑ i, l i = A.trace) ∧ (∀ i, ∑ j, (b i j)^2 = 1) ∧
      (∀ j k, (∑ i, l i * (b i j * b i k)) = A j k) := by
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  let b : Fin n → Fin n → ℝ := fun i j => (U : Matrix (Fin n) (Fin n) ℝ) j i
  refine ⟨h.eigenvalues, b, hA.eigenvalues_nonneg, h.trace_eq_sum_eigenvalues.symm, ?_, ?_⟩
  · intro i
    have hu : (star (U : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    have hi := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hu
    simpa [Matrix.mul_apply, Matrix.star_apply, sq, b] using hi
  · intro j k
    have hi := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T j k) h.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hi
    change A j k = _ at hi
    rw [hi]
    simp only [← Matrix.mul_apply, Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, b, U]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem sphere_mixture {n : ℕ} (m : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (htrace : A.trace = 1 - ∑ i, (m i)^2) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → Fin n → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∀ i, ∑ j, (x i j)^2 = 1) ∧
      (∀ j, ∑ i, p i * x i j = m j) ∧
      (∀ j k, ∑ i, p i * (x i j * x i k) = A j k + m j * m k) := by
  classical
  rcases lt_or_eq_of_le hA.trace_nonneg with hd | hd
  · obtain ⟨l,b,hl,hsum,hb,hentry⟩ := psd_spectral_coordinates A hA
    have hline := fun i => two_sphere_points m (b i) A.trace hd htrace (hb i)
    choose w y hp hw hy hm hxy using hline
    let I := {i : Fin n // 0 < l i}
    let p : I × Fin 2 → ℝ := fun i => (l i.1 / A.trace) * w i.1 i.2
    let x : I × Fin 2 → Fin n → ℝ := fun i => y i.1 i.2
    have hsupport (f : Fin n → ℝ) :
        (∑ i : I, l i * f i) = ∑ i, l i * f i := by
      symm
      apply Finset.sum_congr_set {i | 0 < l i}
      · intros; rfl
      · intro i hi
        have h : l i = 0 := le_antisymm (le_of_not_gt hi) (hl i)
        simp [h]
    have htotal : (∑ i : I, l i / A.trace) = 1 := by
      rw [← Finset.sum_div]
      have hh := hsupport (fun _ => 1)
      simp only [mul_one] at hh
      rw [hh, hsum, div_self hd.ne']
    refine ⟨I × Fin 2, inferInstance, p, x, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact mul_pos (div_pos i.1.property hd) (hp i.1 i.2)
    · change (∑ i : I × Fin 2, (l i.1 / A.trace) * w i.1 i.2) = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hw, mul_one]
      exact htotal
    · intro i
      exact hy i.1 i.2
    · intro j
      change (∑ i : I × Fin 2, (l i.1 / A.trace) * w i.1 i.2 * y i.1 i.2 j) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum, hm, ← Finset.sum_mul, htotal, one_mul]
    · intro j k
      change (∑ i : I × Fin 2, (l i.1 / A.trace) * w i.1 i.2 *
          (y i.1 i.2 j * y i.1 i.2 k)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc (l _ / A.trace), ← Finset.mul_sum, hxy, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul _ _ (m j*m k), htotal, one_mul]
      congr 1
      calc
        (∑ i : I, l i / A.trace * (A.trace * (b i j * b i k))) =
            ∑ i : I, l i * (b i j * b i k) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
        _ = A j k := (hsupport fun i => b i j * b i k).trans (hentry j k)
  · have hzero := hA.trace_eq_zero_iff.mp hd.symm
    have hm : ∑ i, (m i)^2 = 1 := by linarith only [htrace, hd]
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; norm_num
    · simp
    · intro i; exact hm
    · intro j; simp
    · intro j k; simp [hzero]

end LCAntiConc.Quadratic

end

section -- SpectralPartition


open MvPolynomial

namespace LCAntiConc.Quadratic

/-- The target partition preserves moments only through degree two. A finite
probability law on the sphere therefore supplies point-evaluation children,
each with zero covariance. -/
theorem spectral_conditioning_via_quadratic_realization
    (n k : ℕ) (hk : 1 ≤ k) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hL : IsPseudoExp (2 * (k + 1)) L) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (Li : ι → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ),
      IsPartition (2 * (k + 1)) (2 * k) L p Li ∧
      ∑ i, p i * LiqPremiaEq.opNorm (pCov (Li i)) ≤ 1 / Real.sqrt k := by
  classical
  let m (i : Fin n) : ℝ := L (MvPolynomial.X i)
  have hD : 2 ≤ 2 * (k + 1) := by omega
  obtain ⟨ι, inst, p, x, hp, hsum, hsphere, hfirst, hsecond⟩ :=
    sphere_mixture m (pCov L) (cov_posSemidef hL hD) (cov_trace hL hD)
  letI : Fintype ι := inst
  let Li (i : ι) := pointFunctional (x i)
  have hrem : 2 * (k + 1) - 2 * k = 2 := by omega
  have hOne : mixtureFunctional p x 1 = L 1 := by
    rw [hL.2.1]
    simpa only [mixtureFunctional_apply, pointFunctional_apply, map_one, mul_one] using hsum
  have hX (i : Fin n) : mixtureFunctional p x (MvPolynomial.X i) = L (MvPolynomial.X i) := by
    simpa only [mixtureFunctional_apply, pointFunctional_apply, MvPolynomial.eval_X] using hfirst i
  have hXX (i j : Fin n) :
      mixtureFunctional p x (MvPolynomial.X i * MvPolynomial.X j) =
        L (MvPolynomial.X i * MvPolynomial.X j) := by
    have eq := hsecond i j
    rw [pCov_apply hL.2.1] at eq
    simp only [m, sub_add_cancel] at eq
    simpa only [mixtureFunctional_apply, pointFunctional_apply, map_mul, MvPolynomial.eval_X] using eq
  refine ⟨ι, inst, p, Li, ⟨even_two_mul _, by omega, hL, hp, hsum, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hrem]
    exact point_pseudoexp (x i) (hsphere i) (by decide)
  · intro f hf
    have hf' : f.totalDegree ≤ 2 := by simpa only [hrem] using hf
    rw [← mixtureFunctional_apply]
    exact agree_of_totalDegree_le_two hOne hX hXX f hf'
  · have hzero : ∑ i, p i * LiqPremiaEq.opNorm (pCov (Li i)) = 0 := by
      simp [Li, point_covariance_opNorm]
    rw [hzero]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

end LCAntiConc.Quadratic

end

namespace LCAntiConc

/-- **Lemma 4.5** (Spectral Conditioning). Let `Ẽ` be a degree-`2(k+1)` pseudo-expectation
satisfying `{‖v‖² = 1}`. Then there is a degree-`2k` partition `𝒞 = {(pᵢ, Ẽᵢ)}` such that
`𝔼_𝒞 ‖Σ_{Ẽᵢ}‖_op ≤ 1/√k`.

Tiegel, *Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions*,
STOC 2027 submission (manuscript sha256 7164444e…), Lemma 4.5, p.21 (PDF p.23).

**Formalization Note** `k ≥ 1` is added: the bound `1/√k` is undefined at `k = 0`.
`Σ_{Ẽᵢ}` is the pseudo-covariance `pCov`, and `‖·‖_op` the `ℓ²` operator norm. -/
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hL : IsPseudoExp (2 * (k + 1)) L) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (Li : ι → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ),
      IsPartition (2 * (k + 1)) (2 * k) L p Li ∧
      ∑ i, p i * LiqPremiaEq.opNorm (pCov (Li i)) ≤ 1 / Real.sqrt k := LCAntiConc.Quadratic.spectral_conditioning_via_quadratic_realization n k hk L hL

end LCAntiConc
