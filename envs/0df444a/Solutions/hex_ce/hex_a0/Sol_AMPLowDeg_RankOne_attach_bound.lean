-- Prove2me | solution 1 for AMPLowDeg.RankOne.attach_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:32.896011+00:00
-- url     : https://prove2.me/submissions/bfe4ba41-c94a-447f-9d60-6a9f42408e8b

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_5d.hex_b6.Thm_AMPLowDeg_RankOne_lemma_a_2
import Theorems.hex_bf.hex_d2.Thm_AMPLowDeg_RankOne_herm_orthonormal
import Theorems.hex_8c.hex_74.Thm_AMPLowDeg_RankOne_leaf_removal
import Theorems.hex_f1.hex_57.Thm_AMPLowDeg_RankOne_ccum_rep
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_f8.hex_3a.Thm_AMPLowDeg_RankOne_polySmooth_closure
import Theorems.hex_df.hex_2a.Thm_AMPLowDeg_RankOne_aaux_chan
import Theorems.hex_a3.hex_4c.Thm_AMPLowDeg_RankOne_attach_comb
import Theorems.hex_55.hex_68.Thm_AMPLowDeg_RankOne_bessel_eta
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_FAB
open AMPLowDeg.RankOne
def PB (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∃ L : ℕ, ∀ x, |f x| ≤ C * (1 + |x|) ^ L
theorem PB.nonneg_C {f : ℝ → ℝ} {C : ℝ} {L : ℕ} (h : ∀ x, |f x| ≤ C * (1 + |x|) ^ L) : 0 ≤ C := by
  have := h 0
  simp at this
  linarith [abs_nonneg (f 0)]
theorem one_add_abs_pow_le {x : ℝ} {L M : ℕ} (h : L ≤ M) : (1 + |x|) ^ L ≤ (1 + |x|) ^ M :=
  pow_le_pow_right₀ (by linarith [abs_nonneg x]) h
theorem PB.mul {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x * g x) := by
  obtain ⟨hfm, C1, L1, h1⟩ := hf
  obtain ⟨hgm, C2, L2, h2⟩ := hg
  refine ⟨hfm.mul hgm, C1 * C2, L1 + L2, fun x => ?_⟩
  rw [abs_mul, pow_add]
  have := PB.nonneg_C h1
  calc |f x| * |g x| ≤ (C1 * (1 + |x|) ^ L1) * (C2 * (1 + |x|) ^ L2) :=
        mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)
    _ = _ := by ring
theorem PB.add {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x + g x) := by
  obtain ⟨hfm, C1, L1, h1⟩ := hf
  obtain ⟨hgm, C2, L2, h2⟩ := hg
  have c1 := PB.nonneg_C h1
  have c2 := PB.nonneg_C h2
  refine ⟨hfm.add hgm, C1 + C2, L1 + L2, fun x => ?_⟩
  have e1 : (1 + |x|) ^ L1 ≤ (1 + |x|) ^ (L1 + L2) := one_add_abs_pow_le (by omega)
  have e2 : (1 + |x|) ^ L2 ≤ (1 + |x|) ^ (L1 + L2) := one_add_abs_pow_le (by omega)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C1 * (1 + |x|) ^ L1 + C2 * (1 + |x|) ^ L2 := add_le_add (h1 x) (h2 x)
    _ ≤ C1 * (1 + |x|) ^ (L1 + L2) + C2 * (1 + |x|) ^ (L1 + L2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 c1) (mul_le_mul_of_nonneg_left e2 c2)
    _ = _ := by ring
theorem PB.const (c : ℝ) : PB (fun _ => c) :=
  ⟨measurable_const, |c|, 0, fun x => by simp⟩
theorem PB.id : PB (fun x => x) :=
  ⟨measurable_id, 1, 1, fun x => by simp⟩
theorem PB.pow {f : ℝ → ℝ} (hf : PB f) (m : ℕ) : PB (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using PB.const 1
  | succ m ih => simpa [pow_succ] using ih.mul hf
theorem PB.finset_prod {ι : Type*} (T : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ T, PB (f i)) :
    PB (fun x => ∏ i ∈ T, f i x) := by
  induction T using Finset.induction_on with
  | empty => simpa using PB.const 1
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem PB.poly (p : Polynomial ℝ) : PB (fun x => p.eval x) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using PB.const a
  | add p q hp hq => simpa using hp.add hq
  | monomial m a _ => simpa using (PB.const a).mul (PB.id.pow (m + 1))
theorem PB.hermNorm (k : ℕ) : PB (hermNorm k) := by
  have := (PB.poly ((Polynomial.hermite k).map (Int.castRingHom ℝ))).mul
    (PB.const (1 / Real.sqrt (k.factorial)))
  convert this using 2 with x
  simp [AMPLowDeg.RankOne.hermNorm, div_eq_mul_inv]
theorem PB.of_polySmooth {f : ℝ → ℝ} (hf : PolySmooth f) : PB f := by
  obtain ⟨C, L, h⟩ := hf.2 0
  exact ⟨hf.1.continuous.measurable, C, L, fun x => by simpa using h x⟩
theorem one_add_abs_affine (b c y : ℝ) :
    1 + |b + c * y| ≤ ((1 + |b|) * (1 + |c|)) * (1 + |y|) := by
  have h1 : |b + c * y| ≤ |b| + |c| * |y| := by
    calc |b + c * y| ≤ |b| + |c * y| := abs_add_le _ _
      _ = _ := by rw [abs_mul]
  nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg y, mul_nonneg (abs_nonneg b) (abs_nonneg c),
    mul_nonneg (mul_nonneg (abs_nonneg b) (abs_nonneg c)) (abs_nonneg y),
    mul_nonneg (abs_nonneg b) (abs_nonneg y)]
theorem PB.affine {f : ℝ → ℝ} (hf : PB f) (b c : ℝ) : PB (fun y => f (b + c * y)) := by
  obtain ⟨hm, C, L, h⟩ := hf
  have hC := PB.nonneg_C h
  refine ⟨hm.comp (measurable_const.add (measurable_const.mul measurable_id)),
    C * ((1 + |b|) * (1 + |c|)) ^ L, L, fun y => ?_⟩
  calc |f (b + c * y)| ≤ C * (1 + |b + c * y|) ^ L := h _
    _ ≤ C * (((1 + |b|) * (1 + |c|)) * (1 + |y|)) ^ L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_abs_affine b c y) L) hC
    _ = _ := by rw [mul_pow]; ring
theorem integrable_one_add_abs_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : ∀ p : ℕ, Integrable (fun x : ℝ => |x| ^ p) μ) (L : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ L) μ := by
  have : (fun x : ℝ => (1 + |x|) ^ L) =
      fun x => ∑ m ∈ Finset.range (L + 1), |x| ^ m * (L.choose m : ℝ) := by
    funext x
    rw [add_comm, add_pow]
    simp
  rw [this]
  exact integrable_finsetSum _ fun m _ => (hmom m).mul_const _
theorem PB.integrable {f : ℝ → ℝ} (hf : PB f) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : ∀ p : ℕ, Integrable (fun x : ℝ => |x| ^ p) μ) : Integrable f μ := by
  obtain ⟨hm, C, L, h⟩ := hf
  refine Integrable.mono' ((integrable_one_add_abs_pow μ hmom L).const_mul C)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact h x
theorem gauss_mom (p : ℕ) : Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) (p : NNReal)).integrable_norm_pow'
  simpa using this
theorem PB.integrable_gauss {f : ℝ → ℝ} (hf : PB f) : Integrable f (gaussianReal 0 1) :=
  hf.integrable _ gauss_mom
theorem PB.gAvg {f : ℝ → ℝ} (hf : PB f) (s : ℝ) (hs : 0 ≤ s) : PB (fun t => gAvg s t f) := by
  have hmeas : Measurable fun p : ℝ × ℝ => f (s * p.1 + Real.sqrt s * p.2) :=
    hf.1.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  refine ⟨(hmeas.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable, ?_⟩
  obtain ⟨_, C, L, h⟩ := hf
  have hC := PB.nonneg_C h
  set M := ∫ z, (1 + Real.sqrt s * |z|) ^ L ∂(gaussianReal 0 1) with hM
  have hint : Integrable (fun z : ℝ => (1 + Real.sqrt s * |z|) ^ L) (gaussianReal 0 1) := by
    have := (PB.id.affine 0 (Real.sqrt s))
    have h2 : PB (fun z : ℝ => (1 + Real.sqrt s * |z|) ^ L) := by
      refine ⟨by fun_prop, ((1 + Real.sqrt s)) ^ L, L, fun z => ?_⟩
      rw [abs_of_nonneg (by positivity)]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        nlinarith [Real.sqrt_nonneg s, abs_nonneg z, mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg z)]) L
    exact h2.integrable_gauss
  have hM0 : 0 ≤ M := integral_nonneg fun z => by positivity
  refine ⟨C * M * (1 + s) ^ L, L, fun t => ?_⟩
  unfold AMPLowDeg.RankOne.gAvg
  rw [← Real.norm_eq_abs]
  calc ‖∫ z, f (s * t + Real.sqrt s * z) ∂(gaussianReal 0 1)‖
      ≤ ∫ z, C * (1 + s * |t|) ^ L * (1 + Real.sqrt s * |z|) ^ L ∂(gaussianReal 0 1) := by
        refine norm_integral_le_of_norm_le (hint.const_mul _)
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, mul_assoc, ← mul_pow]
        refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) hC)
        have := abs_add_le (s * t) (Real.sqrt s * z)
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (Real.sqrt_nonneg s)] at this
        nlinarith [mul_nonneg (mul_nonneg hs (abs_nonneg t)) (mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg z))]
    _ = C * (1 + s * |t|) ^ L * M := by rw [integral_const_mul]
    _ ≤ C * M * (1 + s) ^ L * (1 + |t|) ^ L := by
        rw [mul_assoc (C * M), ← mul_pow, mul_right_comm]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) (by positivity)
        nlinarith [abs_nonneg t, mul_nonneg hs (abs_nonneg t)]
theorem sp_integrable {n : ℕ} {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ) (u : ι → Fin n → E → ℝ)
    (hu : ∀ P i, Integrable (u P i) (μ i)) :
    Integrable (fun x : Fin n → E => ∑ P, c P * ∏ i, u P i (x i)) (Measure.pi μ) :=
  integrable_finsetSum _ fun P _ => (Integrable.fintype_prod (hu P)).const_mul (c P)
theorem sp_integral {n : ℕ} {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ) (u : ι → Fin n → E → ℝ)
    (hu : ∀ P i, Integrable (u P i) (μ i)) :
    ∫ x, (∑ P, c P * ∏ i, u P i (x i)) ∂(Measure.pi μ) = ∑ P, c P * ∏ i, ∫ y, u P i y ∂(μ i) := by
  rw [integral_finset_sum _ fun P _ => (Integrable.fintype_prod (hu P)).const_mul (c P)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
theorem sp_sq {n : ℕ} {ι : Type*} [Fintype ι] {E : Type*} (c : ι → ℝ) (u : ι → Fin n → E → ℝ)
    (x : Fin n → E) :
    (∑ P, c P * ∏ i, u P i (x i)) ^ 2 =
      ∑ p : ι × ι, (c p.1 * c p.2) * ∏ i, (u p.1 i (x i) * u p.2 i (x i)) := by
  rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.prod_mul_distrib]; ring
noncomputable def Hk {n : ℕ} (k : Fin n → ℕ) (z : Fin n → ℝ) : ℝ := ∏ i, hermNorm (k i) (z i)
theorem herm_ortho_pi (horth : ∀ j k : ℕ, ∫ y, hermNorm j y * hermNorm k y ∂(gaussianReal 0 1) =
      if j = k then 1 else 0) {n : ℕ} (k k' : Fin n → ℕ) :
    ∫ z, Hk k z * Hk k' z ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      if k = k' then 1 else 0 := by
  simp_rw [Hk, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (f := fun i y => hermNorm (k i) y * hermNorm (k' i) y)]
  simp_rw [horth]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem integrable_HkHk {n : ℕ} (k k' : Fin n → ℕ) :
    Integrable (fun z => Hk k z * Hk k' z) (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  simp_rw [Hk, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun i y => hermNorm (k i) y * hermNorm (k' i) y)
    fun i => ((PB.hermNorm _).mul (PB.hermNorm _)).integrable_gauss
theorem bessel_pi (horth : ∀ j k : ℕ, ∫ y, hermNorm j y * hermNorm k y ∂(gaussianReal 0 1) =
      if j = k then 1 else 0) {n : ℕ} (g : (Fin n → ℝ) → ℝ) (K : Finset (Fin n → ℕ))
    (hg2 : Integrable (fun z => g z ^ 2) (Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hgH : ∀ k, Integrable (fun z => Hk k z * g z) (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :
    ∑ k ∈ K, (∫ z, Hk k z * g z ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ 2 ≤
      ∫ z, g z ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  set γn := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set b : (Fin n → ℕ) → ℝ := fun k => ∫ z, Hk k z * g z ∂γn with hb
  have hpt : ∀ z, (g z - ∑ k ∈ K, b k * Hk k z) ^ 2 =
      g z ^ 2 - 2 * ∑ k ∈ K, b k * (Hk k z * g z) +
        ∑ k ∈ K, ∑ k' ∈ K, (b k * b k') * (Hk k z * Hk k' z) := by
    intro z
    have h1 : (∑ k ∈ K, b k * Hk k z) ^ 2 =
        ∑ k ∈ K, ∑ k' ∈ K, (b k * b k') * (Hk k z * Hk k' z) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    have h2 : g z * ∑ k ∈ K, b k * Hk k z = ∑ k ∈ K, b k * (Hk k z * g z) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [sub_sq, h1, ← h2]; ring
  have i1 : Integrable (fun z => ∑ k ∈ K, b k * (Hk k z * g z)) γn :=
    integrable_finsetSum _ fun k _ => (hgH k).const_mul _
  have i2 : Integrable (fun z => ∑ k ∈ K, ∑ k' ∈ K, (b k * b k') * (Hk k z * Hk k' z)) γn :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
      (integrable_HkHk k k').const_mul _
  have h0 : 0 ≤ ∫ z, (g z - ∑ k ∈ K, b k * Hk k z) ^ 2 ∂γn :=
    integral_nonneg fun z => sq_nonneg _
  simp_rw [hpt] at h0
  have hI : ∫ z, (g z ^ 2 - 2 * ∑ k ∈ K, b k * (Hk k z * g z) +
        ∑ k ∈ K, ∑ k' ∈ K, (b k * b k') * (Hk k z * Hk k' z)) ∂γn =
      ∫ z, g z ^ 2 ∂γn - 2 * ∑ k ∈ K, b k * b k + ∑ k ∈ K, b k * b k := by
    rw [integral_add ?_ i2, integral_sub hg2 (i1.const_mul 2), integral_const_mul,
      integral_finset_sum _ fun k _ => (hgH k).const_mul _,
      integral_finset_sum _ fun k _ => integrable_finsetSum _ fun k' _ =>
        (integrable_HkHk k k').const_mul _]
    · have s1 : ∑ i ∈ K, ∫ a, b i * (Hk i a * g a) ∂γn = ∑ k ∈ K, b k * b k :=
        Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]
      have s2 : ∑ i ∈ K, ∫ a, (∑ i_1 ∈ K, b i * b i_1 * (Hk i a * Hk i_1 a)) ∂γn =
          ∑ k ∈ K, b k * b k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_finset_sum _ fun k' _ => (integrable_HkHk _ k').const_mul _]
        simp_rw [integral_const_mul, herm_ortho_pi horth, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, if_pos hk]
      rw [s1, s2]
    · exact hg2.sub (i1.const_mul 2)
  rw [hI] at h0
  have e2 : ∑ k ∈ K, b k * b k = ∑ k ∈ K, b k ^ 2 := Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [e2] at h0
  linarith
theorem PB.iteratedDeriv_of_polySmooth {f : ℝ → ℝ} (hf : PolySmooth f) (j : ℕ) :
    PB (iteratedDeriv j f) := by
  obtain ⟨C, L, h⟩ := hf.2 j
  exact ⟨(hf.1.continuous_iteratedDeriv j (by exact_mod_cast le_top)).measurable, C, L, h⟩
theorem iteratedDeriv_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (b c : ℝ)
    (j : ℕ) : iteratedDeriv j (fun y => φ (b + c * y)) =
      fun y => c ^ j * iteratedDeriv j φ (b + c * y) := by
  have h1 : ContDiff ℝ j (fun x => φ (b + x)) :=
    (hφ.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_comp_const_mul h1 c, iteratedDeriv_comp_const_add]
theorem pow_le_exp_bound (L : ℕ) (y : ℝ) :
    (1 + |y|) ^ L ≤ (L.factorial * Real.exp 1) * Real.exp |y| := by
  have := Real.pow_div_factorial_le_exp (x := 1 + |y|) (by positivity) L
  rw [div_le_iff₀ (by positivity), Real.exp_add] at this
  linarith
theorem herm_coef {φ : ℝ → ℝ} (hφ : PolySmooth φ) (s : ℝ) (hs : 0 < s) (θ : ℝ) (m : ℕ) :
    ∫ y, hermNorm m y * φ (s * θ + Real.sqrt s * y) ∂(gaussianReal 0 1) =
      (Real.sqrt s ^ m / Real.sqrt (m.factorial)) * gAvg s θ (iteratedDeriv m φ) := by
  set f : ℝ → ℝ := fun y => φ (s * θ + Real.sqrt s * y) with hfdef
  have hfc : ContDiff ℝ m f :=
    (hφ.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
      (by exact_mod_cast le_top)
  have hder := iteratedDeriv_affine hφ.1 (s * θ) (Real.sqrt s)
  have hb : ∀ j, ∃ C : ℝ, ∃ L : ℕ, ∀ y,
      |iteratedDeriv j φ (s * θ + Real.sqrt s * y)| ≤ C * (1 + |y|) ^ L := fun j =>
    ((PB.iteratedDeriv_of_polySmooth hφ j).affine (s * θ) (Real.sqrt s)).2
  choose Cf Lf hCL using hb
  set K : ℕ → ℝ := fun j => Real.sqrt s ^ j * |Cf j| * ((Lf j).factorial * Real.exp 1)
  set C : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), K j
  have hK0 : ∀ j, 0 ≤ K j := fun j => by positivity
  have hgrowth : ∃ a : ℝ, 0 < a ∧ a < 2 ∧ ∃ C : ℝ, ∀ j ≤ m, ∀ y : ℝ,
      |iteratedDeriv j f y| ≤ C * Real.exp (C * |y| ^ a) := by
    refine ⟨1, one_pos, by norm_num, C, fun j hj y => ?_⟩
    rw [Real.rpow_one, hder j, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg s)]
    have hKj : K j ≤ C := by
      have := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      linarith
    have hC1 : 1 ≤ C := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (m + 1)) => hK0 i); linarith
    have e1 : Real.exp |y| ≤ Real.exp (C * |y|) :=
      Real.exp_le_exp.2 (le_mul_of_one_le_left (abs_nonneg y) hC1)
    calc Real.sqrt s ^ j * |iteratedDeriv j φ (s * θ + Real.sqrt s * y)|
        ≤ Real.sqrt s ^ j * (|Cf j| * (((Lf j).factorial * Real.exp 1) * Real.exp |y|)) := by
          refine mul_le_mul_of_nonneg_left ((hCL j y).trans ?_) (by positivity)
          exact mul_le_mul (le_abs_self _) (pow_le_exp_bound _ _) (by positivity) (abs_nonneg _)
      _ = K j * Real.exp |y| := by simp only [K]; ring
      _ ≤ C * Real.exp (C * |y|) := mul_le_mul hKj e1 (by positivity) (by linarith)
  rw [lemma_a_2 m f hfc hgrowth, hder m]
  unfold AMPLowDeg.RankOne.gAvg
  rw [integral_const_mul]
  ring
noncomputable def spf {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ) (φ : ι → Fin n → ℝ → ℝ)
    (h : Fin n → ℝ) : ℝ := ∑ P, c P * ∏ i, φ P i (h i)
noncomputable def spG {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ) (φ : ι → Fin n → ℝ → ℝ)
    (θ : Fin n → ℝ) : ℝ := ∑ P, c P * ∏ i, gAvg s (θ i) (φ P i)
theorem spf_integral_z {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) (θ : Fin n → ℝ) :
    ∫ z, spf c φ (fun i => s * θ i + Real.sqrt s * z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = spG s c φ θ := by
  unfold spf spG
  exact sp_integral _ c (fun P i y => φ P i (s * θ i + Real.sqrt s * y))
    (fun P i => ((hφ P i).affine _ _).integrable_gauss)
theorem spf_integrable_z {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) (θ : Fin n → ℝ) :
    Integrable (fun z => spf c φ (fun i => s * θ i + Real.sqrt s * z i))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  unfold spf
  exact sp_integrable _ c (fun P i y => φ P i (s * θ i + Real.sqrt s * y))
    (fun P i => ((hφ P i).affine _ _).integrable_gauss)
theorem spf_sq_integrable_z {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) (θ : Fin n → ℝ) :
    Integrable (fun z => spf c φ (fun i => s * θ i + Real.sqrt s * z i) ^ 2)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have e : (fun z : Fin n → ℝ => spf c φ (fun i => s * θ i + Real.sqrt s * z i) ^ 2) =
      fun z => ∑ p : ι × ι, (c p.1 * c p.2) * ∏ i, (φ p.1 i (s * θ i + Real.sqrt s * z i) *
        φ p.2 i (s * θ i + Real.sqrt s * z i)) :=
    funext fun z => sp_sq c (fun P i y => φ P i (s * θ i + Real.sqrt s * y)) z
  rw [e]
  exact sp_integrable (fun _ => gaussianReal 0 1) (fun p : ι × ι => c p.1 * c p.2)
    (fun p i y => φ p.1 i (s * θ i + Real.sqrt s * y) * φ p.2 i (s * θ i + Real.sqrt s * y))
    (fun p i => (((hφ p.1 i).affine (s * θ i) (Real.sqrt s)).mul
      ((hφ p.2 i).affine (s * θ i) (Real.sqrt s))).integrable_gauss)
theorem spf_herm {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 < s) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PolySmooth (φ P i)) (θ : Fin n → ℝ) (k : Fin n → ℕ) :
    ∫ z, Hk k z * spf c φ (fun i => s * θ i + Real.sqrt s * z i)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (∏ i, (Real.sqrt s ^ k i / Real.sqrt ((k i).factorial))) *
        spG s c (fun P i => iteratedDeriv (k i) (φ P i)) θ := by
  have e : ∀ z : Fin n → ℝ, Hk k z * spf c φ (fun i => s * θ i + Real.sqrt s * z i) =
      ∑ P, c P * ∏ i, (hermNorm (k i) (z i) * φ P i (s * θ i + Real.sqrt s * z i)) := by
    intro z
    unfold spf Hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [e]
  rw [sp_integral _ c (fun P i y => hermNorm (k i) y * φ P i (s * θ i + Real.sqrt s * y))
    (fun P i => ((PB.hermNorm _).mul ((PB.of_polySmooth (hφ P i)).affine _ _)).integrable_gauss)]
  unfold spG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp_rw [herm_coef (hφ P _) s hs]
  rw [Finset.prod_mul_distrib]; ring
theorem spf_hermmul_integrable {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) (θ : Fin n → ℝ) (k : Fin n → ℕ) :
    Integrable (fun z => Hk k z * spf c φ (fun i => s * θ i + Real.sqrt s * z i))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have e : ∀ z : Fin n → ℝ, Hk k z * spf c φ (fun i => s * θ i + Real.sqrt s * z i) =
      ∑ P, c P * ∏ i, (hermNorm (k i) (z i) * φ P i (s * θ i + Real.sqrt s * z i)) := by
    intro z
    unfold spf Hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [e]
  exact sp_integrable _ c (fun P i y => hermNorm (k i) y * φ P i (s * θ i + Real.sqrt s * y))
    (fun P i => ((PB.hermNorm _).mul ((hφ P i).affine _ _)).integrable_gauss)
theorem one_add_abs_two (s t z : ℝ) :
    1 + |s * t + Real.sqrt s * z| ≤ ((1 + |s|) * (1 + |Real.sqrt s|)) * ((1 + |t|) * (1 + |z|)) := by
  have h1 : |s * t + Real.sqrt s * z| ≤ |s| * |t| + |Real.sqrt s| * |z| := by
    calc _ ≤ |s * t| + |Real.sqrt s * z| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  have a := abs_nonneg s; have b := abs_nonneg t; have c := abs_nonneg (Real.sqrt s)
  have d := abs_nonneg z
  nlinarith [mul_nonneg a b, mul_nonneg c d, mul_nonneg (mul_nonneg a b) c,
    mul_nonneg (mul_nonneg a b) d, mul_nonneg (mul_nonneg a c) d, mul_nonneg (mul_nonneg b c) d,
    mul_nonneg (mul_nonneg (mul_nonneg a b) c) d, mul_nonneg a c, mul_nonneg a d, mul_nonneg b c,
    mul_nonneg b d]
theorem prod_affine_integrable_chan (π : Measure ℝ) [IsProbabilityMeasure π]
    (hmom : AllMomentsFinite π) {n : ℕ} (s : ℝ) (v : Fin n → ℝ → ℝ) (hv : ∀ i, PB (v i)) :
    Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, v i (s * w.1 i + Real.sqrt s * w.2 i))
      (chanLaw π n) := by
  have hb : ∀ i, ∃ C : ℝ, ∃ L : ℕ, ∀ x, |v i x| ≤ C * (1 + |x|) ^ L := fun i => (hv i).2
  choose C L hCL using hb
  have hC : ∀ i, 0 ≤ C i := fun i => PB.nonneg_C (hCL i)
  set B : ℝ := (1 + |s|) * (1 + |Real.sqrt s|)
  have hB : 0 ≤ B := by positivity
  have hmeas : Measurable fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i, v i (s * w.1 i + Real.sqrt s * w.2 i) :=
    Finset.measurable_prod Finset.univ fun i _ => (hv i).1.comp
      ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
  have i1 : Integrable (fun t : Fin n → ℝ => ∏ i, (C i * B ^ L i * (1 + |t i|) ^ L i))
      (Measure.pi fun _ : Fin n => π) :=
    Integrable.fintype_prod (f := fun i x => C i * B ^ L i * (1 + |x|) ^ L i)
      fun i => (integrable_one_add_abs_pow π hmom (L i)).const_mul _
  have i2 : Integrable (fun z : Fin n → ℝ => ∏ i, (1 + |z i|) ^ L i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun i x => (1 + |x|) ^ L i)
      fun i => integrable_one_add_abs_pow _ gauss_mom (L i)
  refine Integrable.mono' (i1.mul_prod i2) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  refine (hCL i _).trans ?_
  calc C i * (1 + |s * w.1 i + Real.sqrt s * w.2 i|) ^ L i
      ≤ C i * (B * ((1 + |w.1 i|) * (1 + |w.2 i|))) ^ L i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_abs_two _ _ _) _) (hC i)
    _ = _ := by simp only [mul_pow]; ring
theorem spf_sq_integrable_chan (π : Measure ℝ) [IsProbabilityMeasure π]
    (hmom : AllMomentsFinite π) {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) :
    Integrable (fun w => spf c φ (Hfield s w) ^ 2) (chanLaw π n) := by
  have e : (fun w => spf c φ (Hfield s w) ^ 2) = fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ p : ι × ι, (c p.1 * c p.2) * ∏ i, (φ p.1 i (s * w.1 i + Real.sqrt s * w.2 i) *
        φ p.2 i (s * w.1 i + Real.sqrt s * w.2 i)) :=
    funext fun w => sp_sq c (fun P i y => φ P i y) (Hfield s w)
  rw [e]
  exact integrable_finsetSum _ fun p _ => (prod_affine_integrable_chan π hmom s
    (fun i y => φ p.1 i y * φ p.2 i y) (fun i => (hφ p.1 i).mul (hφ p.2 i))).const_mul _
theorem spG_sq_integrable (π : Measure ℝ) [IsProbabilityMeasure π]
    (hmom : AllMomentsFinite π) {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PB (φ P i)) :
    Integrable (fun θ => spG s c φ θ ^ 2) (Measure.pi fun _ : Fin n => π) := by
  have e : (fun θ => spG s c φ θ ^ 2) = fun θ : Fin n → ℝ =>
      ∑ p : ι × ι, (c p.1 * c p.2) * ∏ i, (gAvg s (θ i) (φ p.1 i) * gAvg s (θ i) (φ p.2 i)) :=
    funext fun θ => sp_sq c (fun P i t => gAvg s t (φ P i)) θ
  rw [e]
  exact sp_integrable (fun _ => π) (fun p : ι × ι => c p.1 * c p.2)
    (fun p i t => gAvg s t (φ p.1 i) * gAvg s t (φ p.2 i))
    (fun p i => (((hφ p.1 i).gAvg s hs).mul ((hφ p.2 i).gAvg s hs)).integrable π hmom)
theorem weight_sq (s : ℝ) (hs : 0 ≤ s) {n : ℕ} (k : Fin n → ℕ) (Q : ℝ) :
    ((∏ i, (Real.sqrt s ^ k i / Real.sqrt ((k i).factorial))) * Q) ^ 2 =
      (∏ i, (s ^ k i / ((k i).factorial : ℝ))) * Q ^ 2 := by
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, ← pow_mul, mul_comm (k i) 2, pow_mul, Real.sq_sqrt hs,
    Real.sq_sqrt (by positivity)]
theorem bessel_total (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 < s) (c : ι → ℝ)
    (φ : ι → Fin n → ℝ → ℝ) (hφ : ∀ P i, PolySmooth (φ P i)) (K : Finset (Fin n → ℕ)) :
    ∑ k ∈ K, (∏ i, (s ^ k i / ((k i).factorial : ℝ))) *
        ∫ θ, spG s c (fun P i => iteratedDeriv (k i) (φ P i)) θ ^ 2 ∂(Measure.pi fun _ : Fin n => π)
      ≤ ∫ w, spf c φ (Hfield s w) ^ 2 ∂(chanLaw π n) := by
  have hφB : ∀ P i, PB (φ P i) := fun P i => PB.of_polySmooth (hφ P i)
  have hiB : ∀ (k : Fin n → ℕ) P i, PB (iteratedDeriv (k i) (φ P i)) :=
    fun k P i => PB.iteratedDeriv_of_polySmooth (hφ P i) (k i)
  have hpt : ∀ θ : Fin n → ℝ, ∑ k ∈ K, (∏ i, (s ^ k i / ((k i).factorial : ℝ))) *
      spG s c (fun P i => iteratedDeriv (k i) (φ P i)) θ ^ 2 ≤
      ∫ z, spf c φ (fun i => s * θ i + Real.sqrt s * z i) ^ 2
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro θ
    have := bessel_pi herm_orthonormal (fun z => spf c φ (fun i => s * θ i + Real.sqrt s * z i)) K
      (spf_sq_integrable_z s c φ hφB θ) (fun k => spf_hermmul_integrable s c φ hφB θ k)
    simp_rw [spf_herm s hs c φ hφ θ, weight_sq s hs.le] at this
    exact this
  have hint := spf_sq_integrable_chan π hmom s c φ hφB
  unfold chanLaw at hint ⊢
  rw [integral_prod _ hint]
  calc ∑ k ∈ K, (∏ i, (s ^ k i / ((k i).factorial : ℝ))) *
        ∫ θ, spG s c (fun P i => iteratedDeriv (k i) (φ P i)) θ ^ 2 ∂(Measure.pi fun _ : Fin n => π)
      = ∫ θ, ∑ k ∈ K, (∏ i, (s ^ k i / ((k i).factorial : ℝ))) *
          spG s c (fun P i => iteratedDeriv (k i) (φ P i)) θ ^ 2 ∂(Measure.pi fun _ : Fin n => π) := by
        rw [integral_finset_sum _ fun k _ =>
          (spG_sq_integrable π hmom s hs.le c _ (hiB k)).const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ _ := by
        refine integral_mono (integrable_finsetSum _ fun k _ =>
          (spG_sq_integrable π hmom s hs.le c _ (hiB k)).const_mul _) hint.integral_prod_left hpt
theorem sq_factor (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : ∀ p : ℕ, Integrable (fun x : ℝ => |x| ^ p) μ) {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (u : ι → Fin n → ℝ → ℝ) (E : Fin n → ℝ → ℝ) (hu : ∀ P i, PB (u P i))
    (hE : ∀ i, PB (E i)) (hcase : ∀ i, (∀ t, E i t = 1) ∨ (∀ P t, u P i t = 1)) :
    ∫ θ, ((∏ i, E i (θ i)) * ∑ P, c P * ∏ i, u P i (θ i)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) =
      (∏ i, ∫ t, E i t ^ 2 ∂μ) *
        ∫ θ, (∑ P, c P * ∏ i, u P i (θ i)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  have e1 : (fun θ : Fin n → ℝ => ((∏ i, E i (θ i)) * ∑ P, c P * ∏ i, u P i (θ i)) ^ 2) =
      fun θ => ∑ p : ι × ι, (c p.1 * c p.2) *
        ∏ i, (E i (θ i) ^ 2 * (u p.1 i (θ i) * u p.2 i (θ i))) := by
    funext θ
    rw [mul_pow, sp_sq c u θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ∏ i, E i (θ i) ^ 2 * (u p.1 i (θ i) * u p.2 i (θ i)) =
        (∏ i, E i (θ i)) ^ 2 * ∏ i, (u p.1 i (θ i) * u p.2 i (θ i)) by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]]
    ring
  have e2 : (fun θ : Fin n → ℝ => (∑ P, c P * ∏ i, u P i (θ i)) ^ 2) =
      fun θ => ∑ p : ι × ι, (c p.1 * c p.2) * ∏ i, (u p.1 i (θ i) * u p.2 i (θ i)) :=
    funext fun θ => sp_sq c u θ
  rw [e1, e2, sp_integral (fun _ => μ) (fun p : ι × ι => c p.1 * c p.2)
      (fun p i t => E i t ^ 2 * (u p.1 i t * u p.2 i t))
      (fun p i => (((hE i).pow 2).mul ((hu p.1 i).mul (hu p.2 i))).integrable μ hmom),
    sp_integral (fun _ => μ) (fun p : ι × ι => c p.1 * c p.2)
      (fun p i t => u p.1 i t * u p.2 i t)
      (fun p i => ((hu p.1 i).mul (hu p.2 i)).integrable μ hmom), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfac : ∀ i, ∫ t, E i t ^ 2 * (u p.1 i t * u p.2 i t) ∂μ =
      (∫ t, E i t ^ 2 ∂μ) * ∫ t, u p.1 i t * u p.2 i t ∂μ := by
    intro i
    rcases hcase i with h | h
    · simp only [h, one_pow, one_mul, integral_const, probReal_univ, smul_eq_mul]
    · simp only [h, mul_one, integral_const, probReal_univ, smul_eq_mul]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib]; ring
theorem gAvg_one (s t : ℝ) : gAvg s t (fun _ => 1) = 1 := by
  simp [AMPLowDeg.RankOne.gAvg]
theorem incid_mkEdge' {n : ℕ} (v w i : Fin n) :
    incid (mkEdge v w) i = (if v = i then 1 else 0) + (if w = i then 1 else 0) := by
  unfold incid mkEdge
  split_ifs <;> simp_all <;> omega
theorem deg_add {n : ℕ} (β γ : Edge n → ℕ) (i : Fin n) : deg (β + γ) i = deg β i + deg γ i := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply, add_mul]
theorem deg_edgeIdx {n : ℕ} (v w i : Fin n) : deg (edgeIdx v w) i = incid (mkEdge v w) i := by
  unfold deg edgeIdx
  simp [ite_mul, Finset.sum_ite_eq']
theorem mem_vertexSet {n : ℕ} (β : Edge n → ℕ) (i : Fin n) :
    i ∈ vertexSet β ↔ ∃ e, 0 < β e ∧ (e.1.1 = i ∨ e.1.2 = i) := by
  unfold vertexSet; simp
theorem incid_pos_iff {n : ℕ} (e : Edge n) (i : Fin n) : 0 < incid e i ↔ (e.1.1 = i ∨ e.1.2 = i) := by
  unfold incid; split_ifs <;> simp_all
theorem deg_pos_iff {n : ℕ} (β : Edge n → ℕ) (i : Fin n) : 0 < deg β i ↔ i ∈ vertexSet β := by
  rw [mem_vertexSet]
  unfold deg
  constructor
  · intro h
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    simp only [ne_eq, mul_eq_zero, not_or] at he
    exact ⟨e, Nat.pos_of_ne_zero he.1, (incid_pos_iff e i).1 (Nat.pos_of_ne_zero he.2)⟩
  · rintro ⟨e, he, hi⟩
    exact lt_of_lt_of_le (Nat.mul_pos he ((incid_pos_iff e i).2 hi))
      (Finset.single_le_sum (f := fun e => β e * incid e i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e))
theorem vertexSet_add {n : ℕ} (β γ : Edge n → ℕ) :
    vertexSet (β + γ) = vertexSet β ∪ vertexSet γ := by
  ext i
  rw [Finset.mem_union, ← deg_pos_iff, ← deg_pos_iff, ← deg_pos_iff, deg_add]
  omega
theorem vertexSet_edgeIdx {n : ℕ} (v w : Fin n) (i : Fin n) :
    i ∈ vertexSet (edgeIdx v w) ↔ (i = v ∨ i = w) := by
  rw [← deg_pos_iff, deg_edgeIdx, incid_mkEdge']
  split_ifs <;> simp_all <;> aesop
theorem mkEdge_endpoint {n : ℕ} (v w : Fin n) :
    (mkEdge v w).1.1 = v ∨ (mkEdge v w).1.2 = v := by
  unfold mkEdge; split_ifs <;> simp
theorem eval_mkEdge_zero {n : ℕ} (β : Edge n → ℕ) (v w : Fin n) (hv : v ∉ vertexSet β) :
    β (mkEdge v w) = 0 := by
  by_contra h
  exact hv ((mem_vertexSet β v).2 ⟨mkEdge v w, Nat.pos_of_ne_zero h, mkEdge_endpoint v w⟩)
theorem occ_zero {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (i : Fin n)
    (hi : i ∉ vertexSet α ∪ {r}) (A : Finset (CumIdx α)) : occ r α A i = 0 := by
  rw [Finset.mem_union, Finset.mem_singleton, not_or] at hi
  unfold occ
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with _ | ⟨e, k⟩
  · simp [Ne.symm hi.2]
  · show incid e i = 0
    by_contra h
    exact hi.1 ((mem_vertexSet α i).2 ⟨e, by have := k.2; omega,
      (incid_pos_iff e i).1 (Nat.pos_of_ne_zero h)⟩)
noncomputable def phiP (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ)
    (P : Finpartition (Finset.univ : Finset (CumIdx α))) (i : Fin n) : ℝ → ℝ :=
  fun x => ∏ A ∈ P.parts, muPost π s (occ r α A i) x
theorem polySmooth_prod {β : Type*} (T : Finset β) (f : β → ℝ → ℝ)
    (hf : ∀ b ∈ T, PolySmooth (f b)) : PolySmooth (fun x => ∏ b ∈ T, f b x) := by
  induction T using Finset.induction_on with
  | empty => simpa using polySmooth_closure.1 1
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact polySmooth_closure.2.2.1 _ _ (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem phiP_smooth (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (P : Finpartition (Finset.univ : Finset (CumIdx α))) (i : Fin n) :
    PolySmooth (phiP π s r α P i) :=
  polySmooth_prod _ _ fun A _ => (post_regular π s hs).2.2.2.1 _
theorem muPost_zero (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (x : ℝ) :
    muPost π s 0 x = 1 := by
  haveI := (post_regular π s hs).1 x
  simp [muPost]
theorem phiP_one (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (P : Finpartition (Finset.univ : Finset (CumIdx α))) (i : Fin n)
    (hi : i ∉ vertexSet α ∪ {r}) : phiP π s r α P i = fun _ => 1 := by
  funext x
  unfold phiP
  exact Finset.prod_eq_one fun A _ => by rw [occ_zero r α i hi A, muPost_zero π s hs]
theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (m : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)) x).hasDerivAt
theorem CcumD_deriv (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ) (w : Fin n) :
    HasDerivAt (fun t => CcumD π s r α k (Function.update h w t))
      (CcumD π s r α (Function.update k w (k w + 1)) h) (h w) := by
  unfold CcumD
  apply HasDerivAt.fun_sum
  intro P _
  have e1 : (fun t => cumCoeff P.parts.card * ∏ i, iteratedDeriv (k i)
      (fun x => ∏ A ∈ P.parts, muPost π s (occ r α A i) x)
      (Function.update h w t i)) = fun t => cumCoeff P.parts.card *
      (iteratedDeriv (k w) (phiP π s r α P w) t *
        ∏ i ∈ Finset.univ.erase w, iteratedDeriv (k i) (phiP π s r α P i) (h i)) := by
    funext t
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; rfl
  have e2 : ∏ i, iteratedDeriv (Function.update k w (k w + 1) i)
      (fun x => ∏ A ∈ P.parts, muPost π s (occ r α A i) x) (h i) =
      iteratedDeriv (k w + 1) (phiP π s r α P w) (h w) *
        ∏ i ∈ Finset.univ.erase w, iteratedDeriv (k i) (phiP π s r α P i) (h i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; rfl
  rw [e1, e2]
  exact ((hasDerivAt_iteratedDeriv (phiP_smooth π s hs r α P w).1 (k w) (h w)).mul_const _).const_mul _
theorem CcumD_const (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ) (w : Fin n)
    (hw : w ∉ vertexSet α ∪ {r}) (hk : k w = 0) (t : ℝ) :
    CcumD π s r α k (Function.update h w t) = CcumD π s r α k h := by
  unfold CcumD
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = w
  · subst hi
    have := phiP_one π s hs r α P i hw
    unfold phiP at this
    rw [hk, this]; simp
  · rw [Function.update_of_ne hi]
theorem eta_smooth (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    PolySmooth (eta π s) := by
  rw [(post_regular π s hs).2.2.2.2.1]; exact (post_regular π s hs).2.2.2.1 1
theorem attached_simple {n : ℕ} (α : Edge n → ℕ) (r : Fin n) (F : Edge n → ℕ)
    (hF : Attached (vertexSet α ∪ {r}) F) : ∀ e, F e = 0 ∨ (F e = 1 ∧ α e = 0) := by
  induction hF with
  | zero => intro e; left; rfl
  | @step F v w hF hw hv0 hvF ih =>
    intro e
    have hvα : v ∉ vertexSet α := fun h => hv0 (Finset.mem_union_left _ h)
    have h0 : (α + F) (mkEdge v w) = 0 :=
      eval_mkEdge_zero _ v w (by rw [vertexSet_add, Finset.mem_union]; exact fun h => h.elim hvα hvF)
    rw [Pi.add_apply] at h0
    simp only [Pi.add_apply, edgeIdx]
    split_ifs with he
    · subst he; right; omega
    · simpa using ih e
theorem struct_attached (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (F : Edge n → ℕ) (hF : Attached (vertexSet α ∪ {r}) F)
    (h : Fin n → ℝ) :
    Ccum π s r (α + F) h =
      (∏ j ∈ vertexSet F \ (vertexSet α ∪ {r}), iteratedDeriv (deg F j - 1) (eta π s) (h j)) *
        CcumD π s r α (fun i => if i ∈ vertexSet α ∪ {r} then deg F i else 0) h := by
  induction hF generalizing h with
  | zero =>
    have e1 : (fun i => if i ∈ vertexSet α ∪ {r} then deg (0 : Edge n → ℕ) i else 0) = 0 := by
      funext i; simp [deg]
    have e2 : vertexSet (0 : Edge n → ℕ) = ∅ := by
      ext i; rw [← deg_pos_iff]; simp [deg]
    rw [add_zero, e1, e2, ccum_rep π n s hs r α h]
    simp
  | @step F v w hF hw hv0 hvF ih =>
    set V0 := vertexSet α ∪ {r} with hV0
    have hvα : v ∉ vertexSet α := fun h => hv0 (Finset.mem_union_left _ h)
    have hvr : v ≠ r := fun h => hv0 (Finset.mem_union_right _ (by simp [h]))
    have hvw : v ≠ w := by
      rintro rfl; rcases hw with h | h
      · exact hv0 h
      · exact hvF h
    have hαF0 : (α + F) (mkEdge v w) = 0 :=
      eval_mkEdge_zero _ v w (by rw [vertexSet_add, Finset.mem_union]; exact fun h => h.elim hvα hvF)
    rw [Pi.add_apply] at hαF0
    have hinc_v : incid (mkEdge v w) v = 1 := by rw [incid_mkEdge']; simp [Ne.symm hvw]
    have hinc_w : incid (mkEdge v w) w = 1 := by rw [incid_mkEdge']; simp [hvw]
    have hinc_o : ∀ i, i ≠ v → i ≠ w → incid (mkEdge v w) i = 0 := by
      intro i h1 h2; rw [incid_mkEdge']; simp [Ne.symm h1, Ne.symm h2]
    have hdegF' : ∀ i, deg (F + edgeIdx v w) i = deg F i + incid (mkEdge v w) i := by
      intro i; rw [deg_add, deg_edgeIdx]
    have hdegFv : deg F v = 0 := by
      by_contra h; exact hvF ((deg_pos_iff F v).1 (Nat.pos_of_ne_zero h))
    have hdegαv : deg α v = 0 := by
      by_contra h; exact hvα ((deg_pos_iff α v).1 (Nat.pos_of_ne_zero h))
    have hdeg : deg (α + (F + edgeIdx v w)) v = 1 := by
      rw [deg_add, hdegF', hdegFv, hdegαv, hinc_v]
    have hAt : (α + (F + edgeIdx v w)) (mkEdge v w) = 1 := by
      show α (mkEdge v w) + (F (mkEdge v w) + edgeIdx v w (mkEdge v w)) = 1
      rw [show edgeIdx v w (mkEdge v w) = 1 from if_pos rfl]; omega
    have hpos : 0 < (α + (F + edgeIdx v w)) (mkEdge v w) := by rw [hAt]; norm_num
    have hupd : Function.update (α + (F + edgeIdx v w)) (mkEdge v w)
        ((α + (F + edgeIdx v w)) (mkEdge v w) - 1) = α + F := by
      funext e
      rw [Function.update_apply]
      by_cases he : e = mkEdge v w
      · rw [if_pos he, hAt, he]
        show 0 = α (mkEdge v w) + F (mkEdge v w)
        omega
      · rw [if_neg he]
        show α e + (F e + edgeIdx v w e) = α e + F e
        rw [show edgeIdx v w e = 0 from if_neg he, add_zero]
    obtain ⟨d, hd, heq⟩ := leaf_removal π n r s hs (α + (F + edgeIdx v w)) v w hvr hdeg hpos h
    rw [hupd] at hd
    simp only [ih] at hd
    rw [heq]
    set W := vertexSet F \ V0 with hW
    have hvW : v ∉ W := fun h => hvF (Finset.mem_sdiff.1 h).1
    have hvset : ∀ j, j ∈ vertexSet (F + edgeIdx v w) ↔ (j ∈ vertexSet F ∨ j = v ∨ j = w) := by
      intro j; rw [vertexSet_add, Finset.mem_union, vertexSet_edgeIdx]
    by_cases hwV0 : w ∈ V0
    · 
      have hWne : ∀ j ∈ W, j ≠ w := fun j hj hjw =>
        (Finset.mem_sdiff.1 hj).2 (hjw ▸ hwV0)
      have hfun : (fun t => (∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s)
          (Function.update h w t j)) * CcumD π s r α (fun i => if i ∈ V0 then deg F i else 0)
            (Function.update h w t)) = fun t => (∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s)
          (h j)) * CcumD π s r α (fun i => if i ∈ V0 then deg F i else 0)
            (Function.update h w t) := by
        funext t
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (hWne j hj)]
      rw [hfun] at hd
      have hD := (CcumD_deriv π s hs r α (fun i => if i ∈ V0 then deg F i else 0) h w).const_mul
        (∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s) (h j))
      rw [hd.unique hD]
      have hW' : vertexSet (F + edgeIdx v w) \ V0 = insert v W := by
        ext j
        rw [Finset.mem_sdiff, hvset, Finset.mem_insert, hW, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1 | h1 | h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h1
          · exact absurd (h1 ▸ hwV0) h2
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨Or.inr (Or.inl h1), h1 ▸ hv0⟩
          · exact ⟨Or.inl h1, h2⟩
      have hk' : (fun i => if i ∈ V0 then deg (F + edgeIdx v w) i else 0) =
          Function.update (fun i => if i ∈ V0 then deg F i else 0) w
            ((if w ∈ V0 then deg F w else 0) + 1) := by
        funext i
        by_cases hiw : i = w
        · subst hiw; rw [Function.update_self, if_pos hwV0, if_pos hwV0, hdegF', hinc_w]
        · rw [Function.update_of_ne hiw]
          split_ifs with hi
          · rw [hdegF', hinc_o i (fun h => hv0 (h ▸ hi)) hiw, add_zero]
          · rfl
      rw [hW', Finset.prod_insert hvW, hk', hdegF', hdegFv, hinc_v]
      have hprodeq : ∏ j ∈ W, iteratedDeriv (deg (F + edgeIdx v w) j - 1) (eta π s) (h j) =
          ∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s) (h j) :=
        Finset.prod_congr rfl fun j hj => by
          rw [hdegF', hinc_o j (fun h => hvW (h ▸ hj)) (hWne j hj), add_zero]
      rw [hprodeq]
      simp only [zero_add, Nat.sub_self, iteratedDeriv_zero]
      ring
    · 
      have hwF : w ∈ vertexSet F := by
        rcases hw with h | h
        · exact absurd h hwV0
        · exact h
      have hwW : w ∈ W := Finset.mem_sdiff.2 ⟨hwF, hwV0⟩
      have hdegw : 1 ≤ deg F w := (deg_pos_iff F w).2 hwF
      set C0 := CcumD π s r α (fun i => if i ∈ V0 then deg F i else 0) h
      set P0 := ∏ j ∈ W.erase w, iteratedDeriv (deg F j - 1) (eta π s) (h j)
      have hfun : (fun t => (∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s)
          (Function.update h w t j)) * CcumD π s r α (fun i => if i ∈ V0 then deg F i else 0)
            (Function.update h w t)) =
          fun t => iteratedDeriv (deg F w - 1) (eta π s) t * P0 * C0 := by
        funext t
        rw [CcumD_const π s hs r α _ h w hwV0 (by simp [hwV0]) t,
          ← Finset.mul_prod_erase _ _ hwW, Function.update_self]
        congr 2
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hfun] at hd
      have hD := ((hasDerivAt_iteratedDeriv (eta_smooth π s hs).1 (deg F w - 1) (h w)).mul_const
        P0).mul_const C0
      rw [hd.unique hD]
      have hW' : vertexSet (F + edgeIdx v w) \ V0 = insert v W := by
        ext j
        rw [Finset.mem_sdiff, hvset, Finset.mem_insert, hW, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1 | h1 | h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1 ▸ hwF, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨Or.inr (Or.inl h1), h1 ▸ hv0⟩
          · exact ⟨Or.inl h1, h2⟩
      have hk' : (fun i => if i ∈ V0 then deg (F + edgeIdx v w) i else 0) =
          (fun i => if i ∈ V0 then deg F i else 0) := by
        funext i
        split_ifs with hi
        · rw [hdegF', hinc_o i (fun h => hv0 (h ▸ hi)) (fun h => hwV0 (h ▸ hi)), add_zero]
        · rfl
      rw [hW', Finset.prod_insert hvW, hk', ← Finset.mul_prod_erase _ _ hwW, hdegF', hdegF',
        hdegFv, hinc_v, hinc_w]
      have hprodeq : ∏ j ∈ W.erase w, iteratedDeriv (deg (F + edgeIdx v w) j - 1) (eta π s) (h j)
          = P0 :=
        Finset.prod_congr rfl fun j hj => by
          rw [hdegF', hinc_o j (fun h => hvW (h ▸ Finset.mem_of_mem_erase hj))
            (Finset.ne_of_mem_erase hj), add_zero]
      rw [hprodeq, show deg F w - 1 + 1 = deg F w + 1 - 1 by omega]
      simp only [zero_add, Nat.sub_self, iteratedDeriv_zero]
      ring
theorem spf_mul_prod {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → Fin n → ℝ → ℝ)
    (e : Fin n → ℝ → ℝ) (h : Fin n → ℝ) :
    (∏ i, e i (h i)) * spf c ψ h = spf c (fun P i x => e i x * ψ P i x) h := by
  unfold spf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib]; ring
theorem spG_factor {n : ℕ} {ι : Type*} [Fintype ι] (s : ℝ) (c : ι → ℝ) (ψ : ι → Fin n → ℝ → ℝ)
    (e : Fin n → ℝ → ℝ) (hcase : ∀ i, e i = (fun _ => 1) ∨ ∀ P, ψ P i = fun _ => 1)
    (θ : Fin n → ℝ) :
    spG s c (fun P i x => e i x * ψ P i x) θ = (∏ i, gAvg s (θ i) (e i)) * spG s c ψ θ := by
  unfold spG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hf : ∀ i, gAvg s (θ i) (fun x => e i x * ψ P i x) =
      gAvg s (θ i) (e i) * gAvg s (θ i) (ψ P i) := by
    intro i
    rcases hcase i with h | h
    · rw [h, gAvg_one, one_mul]; simp only [one_mul]
    · rw [h P, gAvg_one, mul_one]; simp only [mul_one]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]; ring
noncomputable def ccP {n : ℕ} (α : Edge n → ℕ) :
    Finpartition (Finset.univ : Finset (CumIdx α)) → ℝ := fun P => cumCoeff P.parts.card
theorem CcumD_spf (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ) (k : Fin n → ℕ)
    (h : Fin n → ℝ) :
    CcumD π s r α k h = spf (ccP α) (fun P i => iteratedDeriv (k i) (phiP π s r α P i)) h := rfl
theorem A_sq (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (s : ℝ) (hs : 0 < s) (r : Fin n) (α F : Edge n → ℕ) (hF : Attached (vertexSet α ∪ {r}) F) :
    ∫ w, (Aaux π s r (α + F) w) ^ 2 ∂(chanLaw π n) =
      (∏ j ∈ vertexSet F \ (vertexSet α ∪ {r}), aCoef π s (deg F j - 1)) *
        ∫ θ, spG s (ccP α) (fun P i => iteratedDeriv (if i ∈ vertexSet α ∪ {r} then deg F i else 0)
            (phiP π s r α P i)) θ ^ 2 ∂(Measure.pi fun _ : Fin n => π) := by
  set V0 := vertexSet α ∪ {r} with hV0
  set W := vertexSet F \ V0 with hW
  set ψ : Finpartition (Finset.univ : Finset (CumIdx α)) → Fin n → ℝ → ℝ :=
    fun P i => iteratedDeriv (if i ∈ V0 then deg F i else 0) (phiP π s r α P i) with hψ
  set eF : Fin n → ℝ → ℝ :=
    fun i => if i ∈ W then iteratedDeriv (deg F i - 1) (eta π s) else fun _ => 1 with heF
  have hψB : ∀ P i, PB (ψ P i) :=
    fun P i => PB.iteratedDeriv_of_polySmooth (phiP_smooth π s hs r α P i) _
  have heFB : ∀ i, PB (eF i) := by
    intro i; simp only [heF]; split_ifs
    · exact PB.iteratedDeriv_of_polySmooth (eta_smooth π s hs) _
    · exact PB.const 1
  have hcase : ∀ i, eF i = (fun _ => 1) ∨ ∀ P, ψ P i = fun _ => 1 := by
    intro i
    by_cases hi : i ∈ W
    · right; intro P
      have hiV : i ∉ V0 := (Finset.mem_sdiff.1 hi).2
      simp only [hψ, if_neg hiV, iteratedDeriv_zero]
      exact phiP_one π s hs r α P i hiV
    · left; simp only [heF, if_neg hi]
  have hprodW : ∀ h : Fin n → ℝ, ∏ j ∈ W, iteratedDeriv (deg F j - 1) (eta π s) (h j) =
      ∏ i, eF i (h i) := by
    intro h
    have := Finset.prod_ite_mem Finset.univ W (fun j => iteratedDeriv (deg F j - 1) (eta π s) (h j))
    rw [Finset.univ_inter] at this
    rw [← this]
    exact Finset.prod_congr rfl fun i _ => by simp only [heF]; split_ifs <;> rfl
  have hrep : ∀ θ : Fin n → ℝ, ∫ z, Ccum π s r (α + F) (fun i => s * θ i + Real.sqrt s * z i)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (∏ i, gAvg s (θ i) (eF i)) * spG s (ccP α) ψ θ := by
    intro θ
    have hpt : ∀ h : Fin n → ℝ, Ccum π s r (α + F) h =
        spf (ccP α) (fun P i x => eF i x * ψ P i x) h := by
      intro h
      rw [struct_attached π s hs r α F hF h, CcumD_spf, ← spf_mul_prod (ccP α) ψ eF h, hprodW]
    simp_rw [hpt]
    rw [spf_integral_z s (ccP α) _ (fun P i => (heFB i).mul (hψB P i)) θ]
    exact spG_factor s (ccP α) ψ eF hcase θ
  have hae : (fun w => Aaux π s r (α + F) w ^ 2) =ᵐ[chanLaw π n] fun w =>
      (∫ z, Ccum π s r (α + F) (fun i => s * w.1 i + Real.sqrt s * z i)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ 2 :=
    (aaux_chan π hmom n s hs r (α + F)).mono fun w hw => by simp only [hw]
  rw [integral_congr_ae hae]
  simp_rw [hrep]
  unfold chanLaw
  rw [integral_fun_fst (f := fun θ : Fin n → ℝ => ((∏ i, gAvg s (θ i) (eF i)) *
      spG s (ccP α) ψ θ) ^ 2), probReal_univ, one_smul]
  have hcase' : ∀ i, (∀ t, gAvg s t (eF i) = 1) ∨ (∀ P t, gAvg s t (ψ P i) = 1) := by
    intro i
    rcases hcase i with h | h
    · left; intro t; rw [h, gAvg_one]
    · right; intro P t; rw [h P, gAvg_one]
  have hsf := sq_factor π hmom (ccP α) (fun P i t => gAvg s t (ψ P i)) (fun i t => gAvg s t (eF i))
    (fun P i => (hψB P i).gAvg s hs.le) (fun i => (heFB i).gAvg s hs.le) hcase'
  beta_reduce at hsf
  unfold spG
  rw [hsf]
  congr 1
  have := Finset.prod_ite_mem Finset.univ W (fun j => aCoef π s (deg F j - 1))
  rw [Finset.univ_inter] at this
  rw [← this]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ W
  · simp only [heF, if_pos hi]; rfl
  · simp only [heF, if_neg hi, gAvg_one]; simp
end AMPLD_FAB
open AMPLowDeg.RankOne AMPLD_FAB
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hF : ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤ s)
    (α : Edge n → ℕ) :
    ∑ F ∈ (multiIdx n (D - absIdx α)).filter (fun F => Attached (vertexSet α ∪ {r}) F),
        (∫ w, (Aaux π s r (α + F) w) ^ 2 ∂(chanLaw π n)) /
          ((n : ℝ) ^ absIdx (α + F) * (factIdx (α + F) : ℝ)) ≤
      (∫ w, (Ccum π s r α (Hfield s w)) ^ 2 ∂(chanLaw π n)) /
          ((n : ℝ) ^ absIdx α * (factIdx α : ℝ)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
  have hfact : 0 < (factIdx α : ℝ) := by
    unfold factIdx; exact_mod_cast Finset.prod_pos fun e _ => Nat.factorial_pos _
  have hDen : 0 < (n : ℝ) ^ absIdx α * (factIdx α : ℝ) := by positivity
  set Den := (n : ℝ) ^ absIdx α * (factIdx α : ℝ) with hDen_def
  set cK : (Fin n → ℕ) → ℝ := fun k => (∫ θ, spG s (ccP α)
      (fun P i => iteratedDeriv (k i) (phiP π s r α P i)) θ ^ 2 ∂(Measure.pi fun _ : Fin n => π)) / Den
    with hcK_def
  have hcK : ∀ k, 0 ≤ cK k := fun k => div_nonneg (integral_nonneg fun θ => sq_nonneg _) hDen.le
  have ha0 : ∀ k, 0 ≤ aCoef π s k := fun k => integral_nonneg fun t => sq_nonneg _
  have ha : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), aCoef π s k * s ^ k / (k.factorial : ℝ) ≤ s := by
    intro m
    refine le_trans (le_of_eq ?_) ((bessel_eta π hmom s hs m).trans hF)
    exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ F ∈ (multiIdx n (D - absIdx α)).filter (fun F => Attached (vertexSet α ∪ {r}) F),
      (∫ w, (Aaux π s r (α + F) w) ^ 2 ∂(chanLaw π n)) /
          ((n : ℝ) ^ absIdx (α + F) * (factIdx (α + F) : ℝ)) =
        cK (fun i => if i ∈ vertexSet α ∪ {r} then deg F i else 0) *
          (∏ j ∈ vertexSet F \ (vertexSet α ∪ {r}), aCoef π s (deg F j - 1)) /
            (n : ℝ) ^ absIdx F := by
    intro F hFT
    have hFa := (Finset.mem_filter.1 hFT).2
    rw [A_sq π hmom s hs r α F hFa]
    have habs : absIdx (α + F) = absIdx α + absIdx F := by
      unfold absIdx; simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]
    have hfa : factIdx (α + F) = factIdx α := by
      unfold factIdx
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Pi.add_apply]
      rcases attached_simple α r F hFa e with h | ⟨h1, h2⟩
      · rw [h, add_zero]
      · rw [h1, h2]; rfl
    rw [habs, hfa, pow_add]
    simp only [hcK_def, hDen_def]
    have hn' : (0 : ℝ) < (n : ℝ) ^ absIdx F := by positivity
    field_simp
  rw [Finset.sum_congr rfl hterm]
  refine (attach_comb n (D - absIdx α) hn s hs.le (aCoef π s) ha0 ha (vertexSet α ∪ {r}) cK
    hcK).trans ?_
  have hb := bessel_total π hmom s hs (ccP α) (phiP π s r α) (phiP_smooth π s hs r α)
    (Fintype.piFinset fun i : Fin n =>
      if i ∈ vertexSet α ∪ {r} then Finset.range (D - absIdx α + 1) else {0})
  have hC : ∀ w, Ccum π s r α (Hfield s w) = spf (ccP α) (phiP π s r α) (Hfield s w) := by
    intro w
    rw [ccum_rep π n s hs r α, CcumD_spf]
    simp only [Pi.zero_apply, iteratedDeriv_zero]
  simp_rw [hC]
  rw [le_div_iff₀ hDen, Finset.sum_mul]
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hcK_def]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have : (0 : ℝ) < ∏ i, ((k i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  field_simp
