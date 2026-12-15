-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P34.dimensionDependence
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:31:59.240917+00:00
-- url     : https://prove2.me/submissions/500740f5-7d7a-4d1e-acf8-91c801f03e88

import Definitions.hex_de.hex_fa.Def_QAlgorithms_Papers_Independent_Bridge50_P34

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

open QAlgorithms QAlgorithms.Papers.Independent.Bridge50.P34
open QAlgorithms.Papers.Independent.Information100.P08 (formation bellVector)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace P34aux
open Matrix

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma herm_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    (diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian := by
  unfold IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  simp

lemma trace_cfc_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (f : ℝ → ℝ) :
    (cfc f (diagonal (fun i => ((d i : ℝ) : ℂ)))).trace = ∑ i, ((f (d i) : ℝ) : ℂ) := by
  rw [trace_cfc_eq _ (herm_diag d)]
  have := sum_eig_eq (diagonal (fun i => ((d i : ℝ) : ℂ))) 1 (Submonoid.one_mem _) d (by simp)
    (herm_diag d) (fun x => x)
  have key := sum_eig_eq (diagonal (fun i => ((d i : ℝ) : ℂ))) 1 (Submonoid.one_mem _) d (by simp)
    (herm_diag d) f
  have : ∑ i, ((f ((herm_diag d).eigenvalues i) : ℝ) : ℂ) = ((∑ i, f ((herm_diag d).eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, key]
  push_cast; rfl

lemma vn_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    vnEntropy (diagonal (fun i => ((d i : ℝ) : ℂ))) * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  unfold vnEntropy
  rw [trace_cfc_diag]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma traceNorm_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    traceNorm (diagonal (fun i => ((d i : ℝ) : ℂ))) = ∑ i, |d i| := by
  unfold traceNorm
  have : (diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ * diagonal (fun i => ((d i : ℝ) : ℂ)) =
      diagonal (fun i => (((d i)^2 : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; ext i; simp [sq]
  rw [this, trace_cfc_diag, Complex.re_sum]
  simp [Real.sqrt_sq_eq_abs]

lemma negMulLog_add_le {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    Real.negMulLog (p + b) ≤ Real.negMulLog p + Real.negMulLog b := by
  unfold Real.negMulLog
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have h1 : Real.log p ≤ Real.log (p + b) := Real.log_le_log hp' (by linarith)
  have h2 : Real.log b ≤ Real.log (p + b) := Real.log_le_log hb' (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hb]


lemma pert_eq {d : ℕ} (i : Fin d) (ε : ℝ) : perturbedMatrix i ε =
    diagonal (fun j => ((((if j = i then ε * d else 0) + (1 / (d:ℝ) - ε)) : ℝ) : ℂ)) := by
  ext a b
  simp only [perturbedMatrix, pureDensity, ket, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  · simp [hab, EuclideanSpace.single_apply]
    by_cases hai : a = i
    · subst hai
      simp [Ne.symm hab]
    · simp [hai]

lemma unif_eq (d : ℕ) : uniformMatrix d = diagonal (fun _ : Fin d => (((1 / (d:ℝ)) : ℝ) : ℂ)) := by
  ext a b
  simp [uniformMatrix, diagonal_apply, Matrix.one_apply]

lemma part1 (d : ℕ) (hd : 0 < d) (i : Fin d) (epsilon : ℝ)
    (he : 0 < epsilon) (hed : epsilon * d ≤ 1) :
      IsDensityMatrix (perturbedMatrix i epsilon) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) =
        2 * ((d : ℝ) - 1) * epsilon ∧
      vnEntropy (perturbedMatrix i epsilon) ≤
        (1 - epsilon * d) * Real.logb 2 d + binEntropy2 (epsilon * d) ∧
      epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon) ∧
      epsilon * d * Real.logb 2 d - 1 ≤
        epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) * Real.logb 2 d / 2 - 1 ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hb0 : 0 ≤ 1 / (d:ℝ) - epsilon := by
    rw [sub_nonneg, le_div_iff₀ hdR]; linarith
  set lam : Fin d → ℝ := fun j => (if j = i then epsilon * d else 0) + (1 / (d:ℝ) - epsilon) with hlam
  have hsum : ∀ g : ℝ → ℝ, ∑ j, g (lam j) = g (epsilon * d + (1 / d - epsilon)) +
      ((d:ℝ) - 1) * g (1 / d - epsilon) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∀ j ∈ Finset.univ.erase i, g (lam j) = g (1 / d - epsilon) := by
      intro j hj
      simp [hlam, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl this]
    simp [hlam, Finset.card_erase_of_mem]
    left
    rw [Nat.cast_sub (by omega)]
    simp
  have hP : perturbedMatrix i epsilon = diagonal (fun j => ((lam j : ℝ) : ℂ)) := pert_eq i epsilon
  -- entropy of perturbed
  have hl2 : 0 < Real.log 2 := by positivity
  have hSp : vnEntropy (perturbedMatrix i epsilon) * Real.log 2 =
      Real.negMulLog (epsilon * d + (1 / d - epsilon)) +
        ((d:ℝ) - 1) * Real.negMulLog (1 / d - epsilon) := by
    rw [hP, vn_diag, hsum]
  have hSu : vnEntropy (uniformMatrix d) = Real.logb 2 d := by
    have h := vn_diag (fun _ : Fin d => 1 / (d:ℝ))
    rw [← unif_eq] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [Real.logb, eq_div_iff hl2.ne', h]
    simp [Real.negMulLog, Real.log_inv]
    field_simp
  have hH : vnEntropy (perturbedMatrix i epsilon) ≤
        (1 - epsilon * d) * Real.logb 2 d + binEntropy2 (epsilon * d) := by
    rw [← mul_le_mul_iff_of_pos_right hl2, hSp]
    have hbin : binEntropy2 (epsilon * d) * Real.log 2 =
        Real.negMulLog (epsilon * d) + Real.negMulLog (1 - epsilon * d) := by
      unfold binEntropy2
      rw [div_mul_cancel₀ _ hl2.ne', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rw [add_mul, hbin, mul_assoc, Real.logb, div_mul_cancel₀ _ hl2.ne']
    have h1 := negMulLog_add_le (le_of_lt (mul_pos he hdR)) hb0
    have h2 : (1 - epsilon * d) = d * (1 / d - epsilon) := by field_simp
    have h3 : Real.negMulLog (1 - epsilon * d) + (1 - epsilon * d) * Real.log d =
        d * Real.negMulLog (1 / d - epsilon) := by
      rw [h2]
      rcases eq_or_ne (1 / (d:ℝ) - epsilon) 0 with h0 | h0
      · rw [h0]; simp
      unfold Real.negMulLog
      rw [Real.log_mul hdR.ne' h0]
      ring
    nlinarith
  have hD : fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) =
        2 * ((d : ℝ) - 1) * epsilon := by
    unfold fullTraceDistance
    rw [hP, unif_eq, diagonal_sub]
    have : (fun j => ((1 / (d:ℝ) : ℝ) : ℂ) - ((lam j : ℝ) : ℂ)) =
        fun j => ((1 / (d:ℝ) - lam j : ℝ) : ℂ) := by
      ext j; push_cast; ring
    rw [this, traceNorm_diag]
    have := hsum (fun x => |1 / (d:ℝ) - x|)
    rw [this]
    have e1 : 1 / (d:ℝ) - (epsilon * d + (1 / d - epsilon)) = -(epsilon * (d - 1)) := by ring
    have e2 : 1 / (d:ℝ) - (1 / d - epsilon) = epsilon := by ring
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [e1, e2, abs_neg, abs_of_nonneg (mul_nonneg he.le (by linarith)), abs_of_pos he]
    ring
  have hbin1 : binEntropy2 (epsilon * d) ≤ 1 := by
    unfold binEntropy2
    rw [div_le_one hl2]
    exact Real.binEntropy_le_log_two
  have hlogd : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  refine ⟨?_, hD, hH, ?_, ?_, ?_⟩
  · rw [hP]
    refine ⟨?_, ?_⟩
    · rw [posSemidef_diagonal_iff]
      intro j
      simp only [hlam]
      have : 0 ≤ (if j = i then epsilon * d else 0) + (1 / (d:ℝ) - epsilon) := by
        split_ifs <;> nlinarith
      exact_mod_cast this
    · rw [trace_diagonal]
      have := hsum (fun x => x)
      have h' : ∑ j, ((lam j : ℝ) : ℂ) = ((∑ j, lam j : ℝ) : ℂ) := by push_cast; rfl
      rw [h', this]
      have : epsilon * d + (1 / d - epsilon) + ((d:ℝ) - 1) * (1 / d - epsilon) = 1 := by
        field_simp; ring
      rw [this]; simp
  · rw [hSu]; linarith
  · linarith
  · rw [hD, hSu]
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have : 2 * ((d:ℝ) - 1) * epsilon * Real.logb 2 d / 2 ≤ epsilon * d * Real.logb 2 d := by
      have : 2 * ((d:ℝ) - 1) * epsilon * Real.logb 2 d / 2 = ((d:ℝ) - 1) * epsilon * Real.logb 2 d := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hlogd
      nlinarith
    linarith

def ou {ι : Type*} (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun a b => u a * conj (v b)
def ip {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ := ∑ k, conj (u k) * v k

lemma ou_mul {ι : Type*} [Fintype ι] (u v w z : ι → ℂ) : ou u v * ou w z = ip v w • ou u z := by
  ext a b
  simp only [ou, ip, mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma ou_ct {ι : Type*} (u : ι → ℂ) : (ou u u)ᴴ = ou u u := by
  ext a b; simp [ou, conjTranspose_apply, mul_comm]

lemma ip_conj {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ip u v = conj (ip v u) := by
  simp [ip, map_sum, mul_comm]

lemma trace_ou {ι : Type*} [Fintype ι] (u v : ι → ℂ) : (ou u v).trace = ip v u := by
  simp [ou, ip, Matrix.trace, mul_comm]

lemma ou_psd {ι : Type*} [Fintype ι] (u : ι → ℂ) : (ou u u).PosSemidef := by
  have : ou u u = vecMulVec u (star u) := by ext a b; simp [ou, vecMulVec_apply]
  rw [this]; exact posSemidef_vecMulVec_self_star u

open scoped MatrixOrder in
lemma cfc_sqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : B.PosSemidef) :
    cfc Real.sqrt (B * B) = B := by
  have hB' : (0 : Matrix ι ι ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.2 hB
  have hBB : (0 : Matrix ι ι ℂ) ≤ B * B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := hB.1
    have h2 : B * B = Bᴴ * B := by rw [this.eq]
    rw [h2]; exact posSemidef_conjTranspose_mul_self B
  rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt (B * B) hBB]
  exact CFC.sqrt_unique rfl hB'

lemma traceNorm_pure {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ)
    (hψ : ip ψ ψ = 1) (hφ : ip φ φ = 1) (c : ℝ) (hc : ip φ ψ = c) (hc1 : c ^ 2 < 1) :
    traceNorm (ou ψ ψ - ou φ φ) = 2 * Real.sqrt (1 - c ^ 2) := by
  have hc' : ip ψ φ = c := by rw [ip_conj, hc]; simp
  set s := Real.sqrt (1 - c ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  set χ : ι → ℂ := fun a => ψ a - (c : ℂ) * φ a with hχ
  have hoχ : ou χ χ = ou ψ ψ - (c:ℂ) • ou ψ φ - (c:ℂ) • ou φ ψ + ((c:ℂ)^2) • ou φ φ := by
    ext a b; simp [ou, hχ]; ring
  set B : Matrix ι ι ℂ := ((1 / s : ℝ) : ℂ) • ou χ χ + ((s : ℝ) : ℂ) • ou φ φ with hB
  have hBpsd : B.PosSemidef := by
    refine PosSemidef.add ?_ ?_
    · exact (ou_psd χ).smul (by positivity)
    · exact (ou_psd φ).smul (by positivity)
  have hM : (ou ψ ψ - ou φ φ)ᴴ * (ou ψ ψ - ou φ φ) = B * B := by
    rw [conjTranspose_sub, ou_ct, ou_ct, hB, hoχ]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ou_mul, hψ, hφ,
      hc, hc', smul_smul]
    have hs2 : ((s:ℝ):ℂ) ^ 2 = 1 - (c:ℂ) ^ 2 := by exact_mod_cast hss
    have hsne : ((s:ℝ):ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    push_cast
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (ou ψ ψ a b - (c:ℂ) * ou ψ φ a b - (c:ℂ) * ou φ ψ a b + (c:ℂ)^2 * ou φ φ a b - ou φ φ a b * ((s:ℝ):ℂ)^2) * hs2
  unfold traceNorm
  rw [hM, cfc_sqrt_sq B hBpsd, hB, trace_add, trace_smul, trace_smul, trace_ou, trace_ou, hφ]
  have hχχ : ip χ χ = 1 - (c:ℂ)^2 := by
    have := congrArg Matrix.trace hoχ
    rw [trace_ou] at this
    rw [this]
    simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, trace_ou, hψ, hφ, hc, hc']
    ring
  rw [hχχ]
  have hs2 : ((s:ℝ):ℂ) ^ 2 = 1 - (c:ℂ) ^ 2 := by exact_mod_cast hss
  rw [← hs2]
  simp only [smul_eq_mul]
  have : ((1 / s : ℝ) : ℂ) * ((s:ℝ):ℂ) ^ 2 + ((s:ℝ):ℂ) * 1 = ((2 * s : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [this, Complex.ofReal_re]


open QAlgorithms.Papers.Independent.Information100.P08 in
lemma pure_component {I : Type} [Fintype I] (v u : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (h : ‖inner ℂ v u‖ = 1) : pureDensity u = pureDensity v := by
  have hv0 : v ≠ 0 := by intro h0; rw [h0] at hv; simp at hv
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hv0 hu0).1 (by rw [h, hv, hu]; ring)
  have hr1 : ‖r‖ = 1 := by
    have := congrArg norm hr
    rw [norm_smul, hv, hu] at this; linarith
  have hrr : r * conj r = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr1]; simp
  rw [hr]
  ext a b
  simp only [pureDensity, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, map_mul]
  linear_combination (v a * conj (v b)) * hrr

def Qf {I : Type} [Fintype I] (v : I → ℂ) (ρ : Matrix I I ℂ) : ℂ := ∑ a, ∑ b, conj (v a) * ρ a b * v b

lemma Qf_pure {I : Type} [Fintype I] (v u : EuclideanSpace ℂ I) :
    Qf v (pureDensity u) = ((‖inner ℂ v u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← inner_conj_symm]
  simp only [Qf, pureDensity, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, map_sum,
    Finset.sum_mul, Finset.mul_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

open QAlgorithms.Papers.Independent.Information100.P08 in
lemma formation_pure {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (v : EuclideanSpace ℂ (A × B)) (hv : ‖v‖ = 1) :
    formation (pureDensity v) = vnEntropy (traceRight (pureDensity v)) := by
  unfold formation pureRoof
  set sc : EuclideanSpace ℂ (A × B) → ℝ := fun w => vnEntropy (traceRight (pureDensity w))
  suffices hS : {r | ∃ e : PureEnsemble (A × B), pureAverage e = pureDensity v ∧
      r = ∑ x, e.prob x * sc (e.vector x)} = {sc v} by
    rw [hS, csInf_singleton]
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hQ := congrArg (Qf v) he
    have hlin : Qf v (pureAverage e) = ∑ x, ((e.prob x : ℝ) : ℂ) * Qf v (pureDensity (e.vector x)) := by
      have hap : ∀ a b, (pureAverage e) a b = ∑ x, ((e.prob x : ℝ) : ℂ) * pureDensity (e.vector x) a b := by
        intro a b
        simp only [pureAverage]
        rw [Matrix.sum_apply a b Finset.univ (fun x => e.prob x • pureDensity (e.vector x))]
        simp [Complex.real_smul]
      simp only [Qf, hap, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      ring
    have hvv : ‖inner ℂ v v‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    rw [hlin, Qf_pure, hvv] at hQ
    simp only [Qf_pure] at hQ
    have hQ' : ∑ x, e.prob x * ‖inner ℂ v (e.vector x)‖ ^ 2 = 1 := by
      have := congrArg Complex.re hQ
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simpa [sq] using this
    have hle : ∀ x, ‖inner ℂ v (e.vector x)‖ ≤ 1 := fun x => by
      have := norm_inner_le_norm (𝕜 := ℂ) v (e.vector x)
      rw [hv, e.normalized x] at this; simpa using this
    have hzero : ∀ x, e.prob x * (1 - ‖inner ℂ v (e.vector x)‖ ^ 2) = 0 := by
      have hsum : ∑ x, e.prob x * (1 - ‖inner ℂ v (e.vector x)‖ ^ 2) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, e.total, hQ', sub_self]
      have hnn : ∀ x ∈ Finset.univ, 0 ≤ e.prob x * (1 - ‖inner ℂ v (e.vector x)‖ ^ 2) := by
        intro x _
        apply mul_nonneg (e.nonneg x)
        have := hle x
        have h0 := norm_nonneg (inner ℂ v (e.vector x))
        nlinarith
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum x (Finset.mem_univ x)
    have : ∀ x, e.prob x * sc (e.vector x) = e.prob x * sc v := by
      intro x
      rcases (e.nonneg x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := hzero x
        have h2 : 1 - ‖inner ℂ v (e.vector x)‖ ^ 2 = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · linarith
          · exact h
        have h3 : ‖inner ℂ v (e.vector x)‖ = 1 := by
          have h0 := norm_nonneg (inner ℂ v (e.vector x))
          nlinarith [hle x]
        simp only [sc]
        rw [pure_component v (e.vector x) hv (e.normalized x) h3]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, e.total, one_mul]
  · rintro rfl
    refine ⟨⟨1, fun _ => 1, fun _ => v, fun _ => zero_le_one, by simp, fun _ => hv⟩, ?_, by simp⟩
    simp [pureAverage]


def sv {ι : Type} [DecidableEq ι] (f : ι → ℝ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then ((f p.1 : ℝ) : ℂ) else 0

lemma sum_diag {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℂ) :
    ∑ p : ι × ι, (if p.1 = p.2 then F p.1 p.2 else 0) = ∑ k, F k k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma ip_sv {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) :
    ip (fun p => (sv f) p) (fun p => (sv g) p) = ((∑ k, f k * g k : ℝ) : ℂ) := by
  unfold ip sv
  push_cast
  rw [← sum_diag (fun a b => ((f a : ℝ) : ℂ) * ((g b : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h <;> simp [h]

lemma norm_sv {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (h : ∑ k, f k * f k = 1) :
    ‖sv f‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ p : ι × ι, ‖(sv f) p‖ ^ 2 = ∑ k, f k * f k := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [sv, sq]
    · intro b _ hb; simp [sv, Ne.symm hb]
    · simp
  rw [this, h, Real.sqrt_one]

lemma traceRight_sv {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    traceRight (pureDensity (sv f)) = Matrix.diagonal (fun k => (((f k) ^ 2 : ℝ) : ℂ)) := by
  ext a a'
  simp only [traceRight, pureDensity, sv, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : a = a'
  · subst h
    rw [Finset.sum_eq_single a]
    · simp [sq]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : a = b
    · subst hb; simp [Ne.symm h]
    · simp [hb]


lemma part2 : ∃ (c t0 : ℝ) (d0 : ℕ), 0 < c ∧ 0 < t0 ∧ t0 ≤ 1 / Real.exp 1 ∧ 2 ≤ d0 ∧
      ∀ d : ℕ, d0 ≤ d →
      ∃ psi phi : EuclideanSpace ℂ (Fin d × Fin d), ‖psi‖ = 1 ∧ ‖phi‖ = 1 ∧
        fullTraceDistance (pureDensity psi) (pureDensity phi) ≤ t0 ∧
        c * Real.logb 2 d ≤ |vnEntropy (traceRight (pureDensity psi)) - vnEntropy (traceRight (pureDensity phi))| ∧
        formation (pureDensity psi) = vnEntropy (traceRight (pureDensity psi)) ∧
        formation (pureDensity phi) = vnEntropy (traceRight (pureDensity phi)) := by
  refine ⟨(13/85)^2 / 2, 26/85, 3, by norm_num, by norm_num, ?_, le_refl _ |>.trans' (by norm_num), ?_⟩
  · rw [le_div_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    nlinarith
  intro d hd
  have hdpos : 0 < d := by omega
  set k0 : Fin d := ⟨0, hdpos⟩
  have hd1 : (2:ℝ) ≤ (d:ℝ) - 1 := by
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : Real.sqrt ((d:ℝ) - 1) ^ 2 = (d:ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hsqpos : 0 < Real.sqrt ((d:ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  set w : Fin d → ℝ := fun k => if k = k0 then 84/85 else (13/85) / Real.sqrt ((d:ℝ) - 1) with hw
  set g : Fin d → ℝ := fun k => if k = k0 then 1 else 0 with hg
  have hcard : ((Finset.univ.erase k0).card : ℝ) = (d:ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  have hsum : ∀ F : ℝ → ℝ, ∑ k, F (w k) = F (84/85) + ((d:ℝ) - 1) * F ((13/85) / Real.sqrt ((d:ℝ) - 1)) := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have : ∀ j ∈ Finset.univ.erase k0, F (w j) = F ((13/85) / Real.sqrt ((d:ℝ) - 1)) := by
      intro j hj
      simp [hw, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard]
    simp [hw]
  have hww : ∑ k, w k * w k = 1 := by
    have := hsum (fun x => x * x)
    rw [this]
    have e : (13 / 85 / Real.sqrt ((d:ℝ) - 1) * (13 / 85 / Real.sqrt ((d:ℝ) - 1))) =
        (13/85)^2 / ((d:ℝ) - 1) := by
      rw [← sq, div_pow, hsq]
    rw [e]
    field_simp
    ring
  have hgg : ∑ k, g k * g k = 1 := by
    simp [hg]
  have hgw : ∑ k, g k * w k = 84/85 := by
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hg, hb]) (by simp)]
    simp [hg, hw]
  refine ⟨sv w, sv g, norm_sv w hww, norm_sv g hgg, ?_, ?_, formation_pure _ (norm_sv w hww),
    formation_pure _ (norm_sv g hgg)⟩
  · unfold fullTraceDistance
    have e1 : pureDensity (sv w) = ou (fun p => (sv w) p) (fun p => (sv w) p) := rfl
    have e2 : pureDensity (sv g) = ou (fun p => (sv g) p) (fun p => (sv g) p) := rfl
    rw [e1, e2, traceNorm_pure _ _ (by rw [ip_sv, hww]; simp) (by rw [ip_sv, hgg]; simp) (84/85)
      (by rw [ip_sv, hgw]) (by norm_num)]
    have : (1 : ℝ) - (84/85)^2 = (13/85)^2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hl2 : 0 < Real.log 2 := by positivity
    have hS0 : vnEntropy (traceRight (pureDensity (sv g))) = 0 := by
      have h := vn_diag (fun k => (g k) ^ 2)
      rw [← traceRight_sv] at h
      have : ∑ k, Real.negMulLog (g k ^ 2) = 0 :=
        Finset.sum_eq_zero fun k _ => by by_cases hk : k = k0 <;> simp [hg, hk]
      rw [this] at h
      exact (mul_eq_zero.1 h).resolve_right hl2.ne'
    have hS : vnEntropy (traceRight (pureDensity (sv w))) * Real.log 2 =
        Real.negMulLog ((84/85)^2) + ((d:ℝ) - 1) * Real.negMulLog (((13/85) / Real.sqrt ((d:ℝ) - 1))^2) := by
      rw [traceRight_sv, vn_diag, hsum (fun x => Real.negMulLog (x ^ 2))]
    rw [hS0, sub_zero]
    have hq : ((13/85) / Real.sqrt ((d:ℝ) - 1))^2 = (13/85)^2 / ((d:ℝ) - 1) := by
      rw [div_pow, hsq]
    rw [hq] at hS
    have hneg : ((d:ℝ) - 1) * Real.negMulLog ((13/85)^2 / ((d:ℝ) - 1)) =
        (13/85)^2 * (Real.log ((d:ℝ) - 1) - Real.log ((13/85)^2)) := by
      unfold Real.negMulLog
      rw [Real.log_div (by norm_num) (by linarith)]
      field_simp
      ring
    have hlogs : Real.log ((13/85 : ℝ)^2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hnm : 0 ≤ Real.negMulLog ((84/85 : ℝ)^2) := Real.negMulLog_nonneg (by norm_num) (by norm_num)
    have hlogd : Real.log d ≤ 2 * Real.log ((d:ℝ) - 1) := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith)
      norm_num
      nlinarith
    have hSpos : (13/85)^2 / 2 * Real.log d ≤ vnEntropy (traceRight (pureDensity (sv w))) * Real.log 2 := by
      rw [hS, hneg]
      nlinarith
    have hnn : 0 ≤ vnEntropy (traceRight (pureDensity (sv w))) := by
      have : 0 ≤ (13/85 : ℝ)^2 / 2 * Real.log d :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      nlinarith
    rw [abs_of_nonneg hnn, Real.logb, ← mul_div_assoc, div_le_iff₀ hl2]
    exact hSpos

end P34aux

open P34aux in
theorem solution :
    (∀ (d : ℕ) (hd : 0 < d) (i : Fin d) (epsilon : ℝ),
      0 < epsilon → epsilon * d ≤ 1 →
      IsDensityMatrix (perturbedMatrix i epsilon) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) =
        2 * ((d : ℝ) - 1) * epsilon ∧
      vnEntropy (perturbedMatrix i epsilon) ≤
        (1 - epsilon * d) * Real.logb 2 d + binEntropy2 (epsilon * d) ∧
      epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon) ∧
      epsilon * d * Real.logb 2 d - 1 ≤
        epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) * Real.logb 2 d / 2 - 1 ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon)) ∧
    (∃ (c t0 : ℝ) (d0 : ℕ), 0 < c ∧ 0 < t0 ∧ t0 ≤ 1 / Real.exp 1 ∧ 2 ≤ d0 ∧
      ∀ d : ℕ, d0 ≤ d →
      ∃ psi phi : EuclideanSpace ℂ (Fin d × Fin d), ‖psi‖ = 1 ∧ ‖phi‖ = 1 ∧
        fullTraceDistance (pureDensity psi) (pureDensity phi) ≤ t0 ∧
        c * Real.logb 2 d ≤ |vnEntropy (traceRight (pureDensity psi)) - vnEntropy (traceRight (pureDensity phi))| ∧
        formation (pureDensity psi) = vnEntropy (traceRight (pureDensity psi)) ∧
        formation (pureDensity phi) = vnEntropy (traceRight (pureDensity phi))) :=
  ⟨fun d hd i epsilon he hed => part1 d hd i epsilon he hed, part2⟩
