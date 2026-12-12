-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P81.quantum_pinsker
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:09:15.587864+00:00
-- url     : https://prove2.me/submissions/c63fcdf2-65b4-410b-a498-6241b73de9bb

import Definitions.hex_6f.hex_76.Def_QAlgorithms_Papers_Independent_Intakethird100_P81

noncomputable section

open scoped Matrix ComplexOrder ENNReal
open Matrix
open QAlgorithms (IsDensityMatrix traceNorm)
open QAlgorithms.Papers.Independent.Information100.P54 (relativeEntropyBits)

namespace QuantumPinskerBits

/- The scalar and matrix estimates are adapted from the proof of inequality (2.7)
in `Sol_QEntropyRemainder_ineq_2_7`. The argument here uses arbitrary states. -/

/-- A strict rational lower bound for the scalar relative-entropy integrand. -/
private theorem scalarGap_pos {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    0 < x * Real.log x - x + 1 - (3 / 2 : ℝ) * (x - 1)^2 / (x + 2) := by
  let f (t : ℝ) := t * Real.log t - (5 / 2 : ℝ) * t + 7 - 27 / (2 * (t + 2))
  let g (t : ℝ) := Real.log t - 3 / 2 + 27 / (2 * (t + 2)^2)
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hd := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_const t (5 / 2 : ℝ)).mul (hasDerivAt_id t))
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul ((hasDerivAt_id t).add_const 2))
      (by dsimp; positivity)
    convert (hd.add_const 7).sub he using 1
    all_goals try rfl
    all_goals
      dsimp [g, f]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((t - 1)^2 * (t + 8) / (t * (t + 2)^3)) t := by
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul (((hasDerivAt_id t).add_const 2).pow 2))
      (by dsimp; positivity)
    convert ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2 : ℝ)).add he using 1
    all_goals try rfl
    all_goals
      dsimp [g]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg1 : g 1 = 0 := by norm_num [g]
  have hf1 : f 1 = 0 := by norm_num [f]
  have hc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn g s :=
    fun t ht => (hg t (hs t ht)).continuousAt.continuousWithinAt
  have hfc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn f s :=
    fun t ht => (hf t (hs t ht)).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : 0 < deriv g t := by
    rw [(hg t ht).deriv]
    have hsq : 0 < (t - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hp : 0 < f x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn g (Set.Ioc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        exact fun t ht => hder t ht.1 ht.2.ne
      have hanti : StrictAntiOn f (Set.Ioc 0 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc ..) (hfc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        intro t ht
        rw [(hf t ht.1).deriv, ← hg1]
        exact hmono ⟨ht.1, ht.2.le⟩ (by norm_num) ht.2
      rw [← hf1]
      exact hanti ⟨hx, hlt.le⟩ (by norm_num) hlt
    · have hmono : StrictMonoOn g (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        exact fun t ht => hder t (zero_lt_one.trans ht) (ne_of_gt ht)
      have hfmono : StrictMonoOn f (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hfc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        intro t ht
        rw [(hf t (zero_lt_one.trans ht)).deriv, ← hg1]
        exact hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr ht.le) ht
      rw [← hf1]
      exact hfmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr hgt.le) hgt
  convert hp using 1
  dsimp [f]
  field_simp [show x + 2 ≠ 0 by positivity]
  ring

private theorem scalarGap {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : s = 0 → r = 0) :
    (r - s)^2 / (2 * ((r + 2 * s) / 3)) ≤ r * (Real.log r - Real.log s) - r + s := by
  by_cases heq : r = s
  · subst r
    simp
  have hs' : 0 < s := lt_of_le_of_ne hs (fun he => heq ((h he.symm).trans he))
  have hlt : (r - s)^2 / (2 * ((r + 2 * s) / 3)) <
      r * (Real.log r - Real.log s) - r + s := by
    by_cases hr0 : r = 0
    · subst r
      simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [sq_pos_of_pos hs']
    have hr' := lt_of_le_of_ne hr (Ne.symm hr0)
    have hne : r / s ≠ 1 := by rwa [ne_eq, div_eq_iff hs'.ne', one_mul]
    have hp := mul_pos hs' (scalarGap_pos (div_pos hr' hs') hne)
    rw [Real.log_div hr0 hs'.ne'] at hp
    have hden : 0 < r + 2 * s := by positivity
    have hden' : 0 < r / s + 2 := by positivity
    apply (div_lt_iff₀ (by positivity)).2
    have h' := mul_pos hden' hp
    field_simp [hs'.ne', hden'.ne'] at h'
    nlinarith only [h']
  exact hlt.le

/-- Weighted Cauchy–Schwarz with the affine denominator in `scalarGap`. -/
private theorem weighted_bound {k : Type*} [Fintype k] (r s : k → ℝ) (c e : k → ℂ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hsupp : ∀ i, s i = 0 → r i * Complex.normSq (c i) = 0)
    (he : ∑ i, ((r i + 2 * s i) / 3) * Complex.normSq (e i) = 1) :
    let T := ∑ i, (r i - s i) * (c i * e i).re
    let D := ∑ i, (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
    T^2 / 2 ≤ D := by
  dsimp only
  let d (i : k) := (r i + 2 * s i) / 3
  let a (i : k) := |r i - s i| * ‖c i‖ / Real.sqrt (d i)
  let b (i : k) := Real.sqrt (d i) * ‖e i‖
  let q (i : k) := (r i - s i)^2 / d i * Complex.normSq (c i)
  let integrand (i : k) :=
    (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
  let t (i : k) := (r i - s i) * (c i * e i).re
  change (∑ i, t i)^2 / 2 ≤ ∑ i, integrand i
  have hd (i : k) : 0 ≤ d i := by dsimp [d]; linarith [hr i, hs i]
  have hdz (i : k) (h : d i = 0) : r i = s i := by
    dsimp [d] at h
    linarith [hr i, hs i]
  have hab (i : k) : |t i| ≤ a i * b i := by
    by_cases hz : d i = 0
    · simp [a, t, hdz i hz, hz]
    rw [show a i * b i = |r i - s i| * ‖c i * e i‖ by
      have hn := (Real.sqrt_pos.2 (lt_of_le_of_ne (hd i) (Ne.symm hz))).ne'
      unfold a b
      rw [norm_mul]
      field_simp [hn]]
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have ha (i : k) : a i ^ 2 = q i := by
    unfold a q
    rw [div_pow, mul_pow, sq_abs, Complex.sq_norm, Real.sq_sqrt (hd i), mul_div_right_comm]
  have hb (i : k) : b i ^ 2 = d i * Complex.normSq (e i) := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (hd i), Complex.sq_norm]
  have hT : (∑ i, t i)^2 ≤ ∑ i, q i := by
    have ht := (Finset.abs_sum_le_sum_abs t Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hab i)
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp only [ha, hb] at hc
    change (∑ i, a i * b i)^2 ≤ (∑ i, q i) * ∑ i, d i * Complex.normSq (e i) at hc
    rw [he, mul_one] at hc
    exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2 :
      (∑ i, t i)^2 ≤ (∑ i, a i * b i)^2).trans hc
  have hI (i : k) : q i / 2 ≤ integrand i := by
    by_cases hz : Complex.normSq (c i) = 0
    · have hc : c i = 0 := Complex.normSq_eq_zero.mp hz
      simp [q, integrand, hc]
    have hpos := lt_of_le_of_ne (Complex.normSq_nonneg (c i)) (Ne.symm hz)
    have hh := scalarGap (hr i) (hs i) (fun h => (mul_eq_zero.mp (hsupp i h)).resolve_right hz)
    have hq : q i / 2 = (r i - s i)^2 / (2 * d i) * Complex.normSq (c i) := by
      by_cases hz : d i = 0
      · simp [q, hz]
      unfold q
      field_simp [hz]
    rw [hq]
    exact mul_le_mul_of_nonneg_right hh hpos.le
  have hhalf : (∑ i, q i) / 2 = ∑ i, q i / 2 := by rw [Finset.sum_div]
  have hfirst : (∑ i, t i)^2 / 2 ≤ ∑ i, q i / 2 := by
    rw [← hhalf]
    exact div_le_div_of_nonneg_right hT (by norm_num)
  exact hfirst.trans (Finset.sum_le_sum fun i _ => hI i)

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

private theorem col_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem row_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private theorem unitary_mul_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X Y : Matrix n n ℂ) : (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
  calc
    _ = U * X * (star U * U) * Y * star U := by simp only [mul_assoc]
    _ = _ := by rw [(Unitary.mem_iff.mp hU).1, mul_one, mul_assoc U X Y]

/-- A unitary sign matrix realizes the trace norm of a Hermitian matrix. -/
private theorem traceNorm_sign {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ unitary (Matrix n n ℂ), traceNorm X = (X * S).trace.re := by
  let U := hX.eigenvectorUnitary
  let d := hX.eigenvalues
  let ε (x : ℝ) : ℝ := if x < 0 then -1 else 1
  let E := diagonal (fun i => (ε (d i) : ℂ))
  let S := (U : Matrix n n ℂ) * E * star (U : Matrix n n ℂ)
  have hE : star E = E := by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hEE : E * E = 1 := by
    rw [show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : d i < 0 <;> simp [ε, hi]
  have hEu : E ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.mpr (by rw [hE]; exact ⟨hEE, hEE⟩)
  refine ⟨S, (unitary _).mul_mem ((unitary _).mul_mem U.property hEu) (Unitary.star_mem U.property), ?_⟩
  have hspec : X = (U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) *
      star (U : Matrix n n ℂ) := hX.spectral_theorem
  have habs : cfc Real.sqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    rw [hX.eq, ← pow_two, ← cfc_pow_id (R := ℝ) X 2 hX.isSelfAdjoint,
      ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hX.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (by fun_prop)]
    congr 1
    funext x
    exact Real.sqrt_sq_eq_abs x
  have hprod : X * S = (U : Matrix n n ℂ) * diagonal (fun i => ((|d i| : ℝ) : ℂ)) *
      star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hspec]
    unfold S
    rw [unitary_mul_conj U.property, show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal]
    apply congrArg (fun v : n → ℂ => (U : Matrix n n ℂ) * diagonal v * star (U : Matrix n n ℂ))
    funext i
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hi : d i < 0 <;> simp [ε, hi, abs_of_neg, abs_of_nonneg, le_of_not_gt]
  rw [traceNorm, habs, spectral_cfc hX, hprod]

private theorem trace_mixed {U V : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (r s : n → ℝ) (S : Matrix n n ℂ) :
    (((U * diagonal (fun i => (r i : ℂ)) * star U) -
      (V * diagonal (fun i => (s i : ℂ)) * star V)) * S).trace.re =
      ∑ i, ∑ j, (r i - s j) * (((star U * V) i j) * ((star V * S * U) j i)).re := by
  let R := diagonal (fun i => (r i : ℂ))
  let Q := diagonal (fun i => (s i : ℂ))
  let X := U * R * star U - V * Q * star V
  let C := star U * V
  let E := star V * S * U
  have h : X * S = U * ((star U * X * V) * E) * star U := by
    unfold E
    calc
      _ = (U * star U) * X * (V * star V) * S * (U * star U) := by
        rw [(Unitary.mem_iff.mp hU).2, (Unitary.mem_iff.mp hV).2]
        simp
      _ = _ := by simp only [mul_assoc]
  have hX : star U * X * V = R * C - C * Q := by
    unfold X C
    rw [mul_sub, sub_mul]
    calc
      _ = (star U * U) * R * (star U * V) - (star U * V) * Q * (star V * V) := by
        simp only [mul_assoc]
      _ = _ := by rw [(Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hV).1, one_mul, mul_one]
  change (X * S).trace.re = ∑ i, ∑ j, (r i - s j) * (C i j * E j i).re
  rw [h, trace_unitary hU, hX]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, show R = diagonal (fun i => (r i : ℂ)) from rfl,
    show Q = diagonal (fun j => (s j : ℂ)) from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (C i j), ← sub_mul, ← Complex.ofReal_sub, mul_assoc, Complex.mul_re]
  simp

private theorem diag_in_basis {U V : Matrix n n ℂ} {A : Matrix n n ℂ} {r : n → ℝ}
    (hA : A = U * diagonal (fun i => (r i : ℂ)) * star U) (j : n) :
    ((star V * A * V) j j).re = ∑ i, r i * Complex.normSq ((star U * V) i j) := by
  let C := star U * V
  have h : star V * A * V = star C * diagonal (fun i => (r i : ℂ)) * C := by
    rw [hA]
    simp only [C, star_mul, star_star, mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  change ((starRingEnd ℂ (C i j) * (r i : ℂ)) * C i j).re = _
  rw [mul_comm _ (r i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem trace_rotate (U X Y : Matrix n n ℂ) :
    (star U * X * U * Y).trace = (X * (U * Y * star U)).trace := by
  calc
    _ = (star U * (X * (U * Y))).trace := by simp only [mul_assoc]
    _ = ((X * (U * Y)) * star U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

private theorem sum_eigenvalues_density {A : Matrix n n ℂ} (hA : IsDensityMatrix A) :
    ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
  have h := congrArg Complex.re hA.1.isHermitian.trace_eq_sum_eigenvalues
  change (A.trace).re = (∑ i, (hA.1.isHermitian.eigenvalues i : ℂ)).re at h
  simpa only [hA.2, Complex.one_re, Complex.re_sum, Complex.ofReal_re] using h.symm

omit [DecidableEq n] in
private theorem sum_row_weight {k : Type*} [Fintype k] (f : n → ℝ) (w : n × k → ℝ)
    (hw : ∀ i, ∑ j, w (i, j) = 1) : ∑ p, f p.1 * w p = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]

omit [DecidableEq n] in
private theorem sum_col_weight {k : Type*} [Fintype k] (f : k → ℝ) (w : n × k → ℝ)
    (hw : ∀ j, ∑ i, w (i, j) = 1) : ∑ p, f p.2 * w p = ∑ j, f j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_one]

/-- The natural-log bound in the finite branch of `QuantumLoss.umegakiEntropy`. -/
private theorem pinskerNats (ρ σ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    traceNorm (ρ - σ) ^ 2 / 2 ≤
      (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re := by
  let U : Matrix n n ℂ := hρ.1.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.1.isHermitian.eigenvectorUnitary
  let r := hρ.1.isHermitian.eigenvalues
  let s := hσ.1.isHermitian.eigenvalues
  have hU : U ∈ unitary (Matrix n n ℂ) := hρ.1.isHermitian.eigenvectorUnitary.property
  have hV : V ∈ unitary (Matrix n n ℂ) := hσ.1.isHermitian.eigenvectorUnitary.property
  have hρform : ρ = U * diagonal (fun i => (r i : ℂ)) * star U := hρ.1.isHermitian.spectral_theorem
  have hσform : σ = V * diagonal (fun j => (s j : ℂ)) * star V := hσ.1.isHermitian.spectral_theorem
  have hr : ∀ i, 0 ≤ r i := hρ.1.eigenvalues_nonneg
  have hs : ∀ j, 0 ≤ s j := hσ.1.eigenvalues_nonneg
  have hrtrace : ∑ i, r i = 1 := sum_eigenvalues_density hρ
  have hstrace : ∑ j, s j = 1 := sum_eigenvalues_density hσ
  let C := star U * V
  let w (ij : n × n) := Complex.normSq (C ij.1 ij.2)
  have hC : C ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have hrow (i : n) : ∑ j, w (i, j) = 1 := row_normSq hC i
  have hcol (j : n) : ∑ i, w (i, j) = 1 := col_normSq hC j
  have hsupp (ij : n × n) (hj : s ij.2 = 0) : r ij.1 * w ij = 0 := by
    let v : n → ℂ := ⇑(hσ.1.isHermitian.eigenvectorBasis ij.2)
    have hv : v ∈ LinearMap.ker σ.mulVecLin := by
      change σ *ᵥ v = 0
      rw [hσ.1.isHermitian.mulVec_eigenvectorBasis ij.2]
      change s ij.2 • v = 0
      rw [hj, zero_smul]
    have hρv : ρ *ᵥ v = 0 := hker hv
    have hUv : (star U * ρ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
    have hrot : star U * ρ = diagonal (fun i => (r i : ℂ)) * star U := by
      rw [hρform, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]
    have hvform : V *ᵥ Pi.single ij.2 (1 : ℂ) = v :=
      hσ.1.isHermitian.eigenvectorUnitary_mulVec ij.2
    rw [hrot, ← hvform, Matrix.mulVec_mulVec, mul_assoc, Matrix.mulVec_single_one] at hUv
    have hcoord : (r ij.1 : ℂ) * C ij.1 ij.2 = 0 := by
      simpa only [Matrix.col_apply, Matrix.diagonal_mul, Pi.zero_apply] using congrFun hUv ij.1
    rcases mul_eq_zero.mp hcoord with h | h
    · exact mul_eq_zero.mpr (Or.inl (Complex.ofReal_eq_zero.mp h))
    · simp [w, h]
  have hlogρ : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re =
      ∑ i, r i * Real.log (r i) := by
    rw [spectral_cfc hρ.1.isHermitian]
    change (U * diagonal (fun i => ((r i * Real.log (r i) : ℝ) : ℂ)) * star U).trace.re = _
    rw [trace_unitary hU]
    simp [Matrix.trace_diagonal, Complex.re_sum]
  have hlogσ : (ρ * cfc Real.log σ).trace.re = ∑ ij : n × n, (r ij.1 * Real.log (s ij.2)) * w ij := by
    rw [spectral_cfc hσ.1.isHermitian]
    change (ρ * (V * diagonal (fun j => (Real.log (s j) : ℂ)) * star V)).trace.re = _
    rw [← trace_rotate, trace_diag_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [diag_in_basis (V := V) hρform, Finset.sum_mul, mul_right_comm]
    rfl
  have hD : (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re =
      ∑ ij : n × n, (r ij.1 * (Real.log (r ij.1) - Real.log (s ij.2)) - r ij.1 + s ij.2) * w ij := by
    rw [Matrix.trace_sub, Complex.sub_re, hlogρ, hlogσ]
    simp only [mul_sub, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_row_weight (fun i => r i * Real.log (r i)) w hrow,
      sum_row_weight r w hrow, sum_col_weight s w hcol, hrtrace, hstrace]
    ring
  obtain ⟨S, hS, hnorm⟩ := traceNorm_sign (hρ.1.isHermitian.sub hσ.1.isHermitian)
  let E := star V * S * U
  have hE : E ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem
    ((unitary _).mul_mem (Unitary.star_mem hV) hS) hU
  let e (ij : n × n) := Complex.normSq (E ij.2 ij.1)
  have he : ∑ ij : n × n, ((r ij.1 + 2 * s ij.2) / 3) * e ij = 1 := by
    simp only [add_div, add_mul, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [sum_row_weight r e (col_normSq hE), sum_col_weight s e (row_normSq hE), hrtrace, hstrace]
    norm_num
  have hT : traceNorm (ρ - σ) = ∑ ij : n × n, (r ij.1 - s ij.2) * (C ij.1 ij.2 * E ij.2 ij.1).re := by
    rw [hnorm, Fintype.sum_prod_type]
    have h := trace_mixed hU hV r s S
    rwa [← hρform, ← hσform] at h
  rw [hT, hD]
  exact weighted_bound (fun ij : n × n => r ij.1) (fun ij : n × n => s ij.2)
    (fun ij => C ij.1 ij.2) (fun ij => E ij.2 ij.1) (fun ij => hr ij.1) (fun ij => hs ij.2) hsupp he

end QuantumPinskerBits

/-- Quantum Pinsker's inequality for relative entropy measured in bits. -/
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (rho sigma : Matrix I I ℂ) (hrho : IsDensityMatrix rho)
    (hsigma : IsDensityMatrix sigma) :
    ENNReal.ofReal ((traceNorm (rho - sigma)) ^ 2 / (2 * Real.log 2)) ≤
      relativeEntropyBits rho sigma := by
  rw [relativeEntropyBits, dif_pos ⟨hrho, hsigma⟩, QAlgorithms.QuantumLoss.umegakiEntropy]
  by_cases hker : LinearMap.ker sigma.mulVecLin ≤ LinearMap.ker rho.mulVecLin
  · rw [if_pos hker, ← div_div, ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num))]
    exact ENNReal.div_le_div_right
      (ENNReal.ofReal_le_ofReal (QuantumPinskerBits.pinskerNats rho sigma hrho hsigma hker)) _
  · rw [if_neg hker, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
