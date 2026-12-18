-- Prove2me | solution 1 for QVolKLS.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:19.488478+00:00
-- url     : https://prove2.me/submissions/c0405cf0-8946-4478-bebb-8ae7f1c90a8f

import Definitions.hex_dc.hex_d7.Def_QVolKLS_SampleOp

set_option autoImplicit false

open QVolKLS
open scoped ENNReal ComplexConjugate

namespace L34Aux

variable {Ω : Type*} [Fintype Ω] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real fourth-moment norm. -/
noncomputable def F4 (π : Ω → ℝ) (Ψ : Ω → H) : ℝ := (∑ x, ‖Ψ x‖ ^ 4 / π x) ^ (1 / 4 : ℝ)

/-- The joint squared norm. -/
noncomputable def jn (Ψ : Ω → H) : ℝ := ∑ x, ‖Ψ x‖ ^ 2

lemma fourthMomentNorm_eq (π : Ω → ℝ) (hπ : ∀ x, 0 < π x) (Ψ : Ω → H) :
    fourthMomentNorm π Ψ = ENNReal.ofReal (F4 π Ψ) := by
  unfold fourthMomentNorm F4
  have h : ∀ x, ((‖Ψ x‖₊ : ℝ≥0∞)) ^ 4 / ENNReal.ofReal (π x) =
      ENNReal.ofReal (‖Ψ x‖ ^ 4 / π x) := by
    intro x
    rw [ENNReal.ofReal_div_of_pos (hπ x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      enorm_eq_nnnorm]
  simp only [h]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (by positivity) (hπ x).le),
    ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hπ x).le) (by norm_num)]

lemma rpow_quarter_pow (π a : ℝ) (hπ : 0 < π) (ha : 0 ≤ a) :
    (a / π ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = a ^ 4 / π := by
  rw [Real.div_rpow ha (Real.rpow_nonneg hπ.le _), ← Real.rpow_mul hπ.le]
  norm_num

/-- Minkowski's inequality for the fourth-moment norm under a pointwise bound. -/
lemma F4_le_add (π : Ω → ℝ) (hπ : ∀ x, 0 < π x) (Ψ Φ : Ω → H) (c : Ω → ℝ)
    (hc : ∀ x, 0 ≤ c x) (h : ∀ x, ‖Φ x‖ ≤ ‖Ψ x‖ + c x) :
    F4 π Φ ≤ F4 π Ψ + (∑ x, c x ^ 4 / π x) ^ (1 / 4 : ℝ) := by
  unfold F4
  set f : Ω → ℝ := fun x => ‖Ψ x‖ / π x ^ (1 / 4 : ℝ) with hf
  set g : Ω → ℝ := fun x => c x / π x ^ (1 / 4 : ℝ) with hg
  have hf0 : ∀ x ∈ (Finset.univ : Finset Ω), 0 ≤ f x := fun x _ =>
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hπ x).le _)
  have hg0 : ∀ x ∈ (Finset.univ : Finset Ω), 0 ≤ g x := fun x _ =>
    div_nonneg (hc x) (Real.rpow_nonneg (hπ x).le _)
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := f) (g := g) (p := 4)
    (by norm_num) hf0 hg0
  have e1 : ∑ x, f x ^ (4 : ℝ) = ∑ x, ‖Ψ x‖ ^ 4 / π x :=
    Finset.sum_congr rfl fun x _ => rpow_quarter_pow _ _ (hπ x) (norm_nonneg _)
  have e2 : ∑ x, g x ^ (4 : ℝ) = ∑ x, c x ^ 4 / π x :=
    Finset.sum_congr rfl fun x _ => rpow_quarter_pow _ _ (hπ x) (hc x)
  have e3 : ∑ x, ‖Φ x‖ ^ 4 / π x ≤ ∑ x, (f x + g x) ^ (4 : ℝ) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have : f x + g x = (‖Ψ x‖ + c x) / π x ^ (1 / 4 : ℝ) := by simp only [hf, hg]; ring
    rw [this, rpow_quarter_pow _ _ (hπ x) (add_nonneg (norm_nonneg _) (hc x))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h x) 4) (hπ x).le
  rw [e1, e2] at hmink
  calc (∑ x, ‖Φ x‖ ^ 4 / π x) ^ (1 / 4 : ℝ) ≤ (∑ x, (f x + g x) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hπ x).le) e3
          (by norm_num)
    _ ≤ _ := hmink

/-- The cost of one counted operation. -/
lemma cost_le (πv πu : Ω → ℝ) (hv : ∀ x, 0 ≤ πv x) (hu : ∀ x, 0 < πu x) (B : ℝ) (hB : 0 ≤ B)
    (hmom : ∑ x, πv x ^ 2 / πu x ≤ B ^ 4) :
    (∑ x, (2 * Real.sqrt (πv x)) ^ 4 / πu x) ^ (1 / 4 : ℝ) ≤ 2 * B := by
  have e : ∑ x, (2 * Real.sqrt (πv x)) ^ 4 / πu x = 16 * ∑ x, πv x ^ 2 / πu x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : Real.sqrt (πv x) ^ 4 = πv x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hv x)]
    rw [mul_pow, this]
    ring
  rw [e]
  have h16 : 16 * ∑ x, πv x ^ 2 / πu x ≤ (2 * B) ^ 4 := by nlinarith
  calc (16 * ∑ x, πv x ^ 2 / πu x) ^ (1 / 4 : ℝ) ≤ ((2 * B) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by
          have : 0 ≤ ∑ x, πv x ^ 2 / πu x :=
            Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hu x).le
          linarith) h16 (by norm_num)
    _ = 2 * B := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

lemma inner_overlap (π : Ω → ℝ) (Ψ : Ω → H) (v : H) :
    ∑ y, ((Real.sqrt (π y) : ℝ) : ℂ) * inner ℂ (Ψ y) v = inner ℂ (SampleOp.overlap π Ψ) v := by
  unfold SampleOp.overlap
  rw [sum_inner]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal]

lemma overlap_norm_le (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (hsum : ∑ x, π x = 1) (Ψ : Ω → H)
    (hΨ : jn Ψ = 1) : ‖SampleOp.overlap π Ψ‖ ≤ 1 := by
  unfold SampleOp.overlap
  have h1 : ‖∑ x, ((Real.sqrt (π x) : ℝ) : ℂ) • Ψ x‖ ≤ ∑ x, Real.sqrt (π x) * ‖Ψ x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : (∑ x, Real.sqrt (π x) * ‖Ψ x‖) ^ 2 ≤ (∑ x, Real.sqrt (π x) ^ 2) * ∑ x, ‖Ψ x‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x, Real.sqrt (π x) ^ 2 = 1 := by
    rw [← hsum]; exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hπ x)
  unfold jn at hΨ
  rw [h3, hΨ, one_mul] at h2
  have h4 : ∑ x, Real.sqrt (π x) * ‖Ψ x‖ ≤ 1 := by
    have h0 : 0 ≤ ∑ x, Real.sqrt (π x) * ‖Ψ x‖ :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith
  exact h1.trans h4

section proj

variable (P : H →L[ℂ] H) (hP : IsOrthProj P)
include hP

lemma proj_inner_self (u : H) : inner ℂ u (P u) = ((‖P u‖ : ℂ)) ^ 2 := by
  have : inner ℂ u (P u) = inner ℂ (P u) (P u) := by
    rw [hP.2 u (P u), hP.1 u]
  rw [this]
  exact inner_self_eq_norm_sq_to_K _

lemma proj_inner_comm (u v : H) : inner ℂ (P u) (P v) = inner ℂ u (P v) := by
  rw [hP.2 u (P v), hP.1 v]

lemma proj_norm_le (u : H) : ‖P u‖ ≤ ‖u‖ := by
  have h1 : ‖P u‖ ^ 2 = RCLike.re (inner ℂ u (P u)) := by
    rw [proj_inner_self P hP u]; norm_cast
  have h2 : RCLike.re (inner ℂ u (P u)) ≤ ‖u‖ * ‖P u‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (P u)) with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

lemma refl_norm (u : H) : ‖u - (2 : ℂ) • P u‖ = ‖u‖ := by
  have h : ‖u - (2 : ℂ) • P u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, proj_inner_self P hP u, norm_smul]
    have : RCLike.re ((2 : ℂ) * ((‖P u‖ : ℂ)) ^ 2) = 2 * ‖P u‖ ^ 2 := by
      norm_cast
    rw [this]
    simp only [Complex.norm_ofNat]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end proj

end L34Aux

namespace L34Aux

variable {Ω : Type*} [Fintype Ω] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma phase_identity (θ : ℝ) :
    2 * (Complex.exp (θ * Complex.I) - 1).re + ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = 0 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma phase_norm_le (θ : ℝ) : ‖Complex.exp (θ * Complex.I) - 1‖ ≤ 2 := by
  calc ‖Complex.exp (θ * Complex.I) - 1‖ ≤ ‖Complex.exp (θ * Complex.I)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

lemma re_mul_normsq (c : ℂ) (r : ℝ) : (c * ((r : ℂ)) ^ 2).re = c.re * r ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- One operation preserves the joint norm and raises the fourth-moment norm by at most `2B`
if it is counted. -/
lemma step {k : ℕ} (πs : Fin k → Ω → ℝ) (hpos : ∀ v x, 0 < πs v x) (hsum : ∀ v, ∑ x, πs v x = 1)
    (B : ℝ) (hB : 0 ≤ B) (hmom : ∀ u v, ∑ x, πs v x ^ 2 / πs u x ≤ B ^ 4)
    (op : SampleOp Ω k H) (Ψ : Ω → H) (hΨ : jn Ψ = 1) :
    jn (op.apply πs Ψ) = 1 ∧
      ∀ u, F4 (πs u) (op.apply πs Ψ) ≤ F4 (πs u) Ψ + (if op.isCounted then 2 * B else 0) := by
  cases op with
  | sampleControlled V =>
    have hn : ∀ x, ‖SampleOp.apply πs (SampleOp.sampleControlled V) Ψ x‖ = ‖Ψ x‖ :=
      fun x => (V x).norm_map (Ψ x)
    refine ⟨?_, fun u => ?_⟩
    · unfold jn; simp only [hn]; exact hΨ
    · simp only [SampleOp.isCounted, Bool.false_eq_true, if_false, add_zero]
      unfold F4; simp only [hn]; exact le_refl _
  | selectivePhase v θ P hP =>
    set c : ℂ := Complex.exp (θ * Complex.I) - 1 with hc
    set o : H := SampleOp.overlap (πs v) Ψ with ho
    have happ : ∀ y, SampleOp.apply πs (SampleOp.selectivePhase v θ P hP) Ψ y =
        Ψ y + c • (((Real.sqrt (πs v y) : ℝ) : ℂ) • P o) := fun y => rfl
    have ho1 : ‖o‖ ≤ 1 := overlap_norm_le (πs v) (fun x => (hpos v x).le) (hsum v) Ψ hΨ
    have hPo : ‖P o‖ ≤ 1 := (proj_norm_le P hP o).trans ho1
    refine ⟨?_, fun u => ?_⟩
    · unfold jn
      simp only [happ]
      have hterm : ∀ y, ‖Ψ y + c • (((Real.sqrt (πs v y) : ℝ) : ℂ) • P o)‖ ^ 2 =
          ‖Ψ y‖ ^ 2 + 2 * (c * (((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o))).re +
            ‖c‖ ^ 2 * πs v y * ‖P o‖ ^ 2 := by
        intro y
        rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_smul_right, norm_smul, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          mul_pow, Real.sq_sqrt (hpos v y).le]
        simp only [RCLike.re_to_complex]
        ring
      simp only [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ y, 2 * (c * (((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o))).re =
          2 * (c * ((‖P o‖ : ℂ)) ^ 2).re := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, inner_overlap,
          proj_inner_self P hP]
      have hs2 : ∑ y, ‖c‖ ^ 2 * πs v y * ‖P o‖ ^ 2 = ‖c‖ ^ 2 * ‖P o‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum v]; ring
      unfold jn at hΨ
      rw [hs1, hs2, hΨ, re_mul_normsq]
      have := phase_identity θ
      rw [← hc] at this
      nlinarith [this]
    · simp only [SampleOp.isCounted, if_true]
      refine (F4_le_add (πs u) (hpos u) Ψ _ (fun y => 2 * Real.sqrt (πs v y))
        (fun y => by positivity) fun y => ?_).trans ?_
      · rw [happ]
        refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have h2 := phase_norm_le θ
        rw [← hc] at h2
        have h3 : 0 ≤ Real.sqrt (πs v y) := Real.sqrt_nonneg _
        have h4 : 0 ≤ ‖P o‖ := norm_nonneg _
        nlinarith [mul_le_mul h2 (le_refl (Real.sqrt (πs v y) * ‖P o‖)) (by positivity)
          (by norm_num : (0 : ℝ) ≤ 2), mul_le_mul_of_nonneg_left hPo h3]
      · have := cost_le (πs v) (πs u) (fun x => (hpos v x).le) (hpos u) B hB (hmom u v)
        linarith
  | ctrlRefl v P hP =>
    set o : H := SampleOp.overlap (πs v) Ψ with ho
    have happ : ∀ y, SampleOp.apply πs (SampleOp.ctrlRefl v P hP) Ψ y =
        (Ψ y - (2 : ℂ) • P (Ψ y)) + ((2 * Real.sqrt (πs v y) : ℝ) : ℂ) • P o := by
      intro y
      change (Ψ y - P (Ψ y)) + P ((2 * ((Real.sqrt (πs v y) : ℝ) : ℂ)) • o - Ψ y) = _
      rw [map_sub, map_smul, two_smul]
      push_cast
      abel
    have ho1 : ‖o‖ ≤ 1 := overlap_norm_le (πs v) (fun x => (hpos v x).le) (hsum v) Ψ hΨ
    have hPo : ‖P o‖ ≤ 1 := (proj_norm_le P hP o).trans ho1
    refine ⟨?_, fun u => ?_⟩
    · unfold jn
      simp only [happ]
      have hterm : ∀ y, ‖(Ψ y - (2 : ℂ) • P (Ψ y)) +
          ((2 * Real.sqrt (πs v y) : ℝ) : ℂ) • P o‖ ^ 2 =
          ‖Ψ y‖ ^ 2 - 4 * ((((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o))).re +
            4 * πs v y * ‖P o‖ ^ 2 := by
        intro y
        have hA : inner ℂ (Ψ y - (2 : ℂ) • P (Ψ y)) (P o) = - inner ℂ (Ψ y) (P o) := by
          rw [inner_sub_left, inner_smul_left, proj_inner_comm P hP]
          simp only [map_ofNat]
          ring
        rw [norm_add_sq (𝕜 := ℂ), refl_norm P hP, inner_smul_right, hA, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (hpos v y).le]
        simp only [RCLike.re_to_complex]
        have : ((((2 * Real.sqrt (πs v y) : ℝ) : ℂ)) * -inner ℂ (Ψ y) (P o)).re =
            -2 * ((((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o))).re := by
          push_cast
          rw [show (2 * ((Real.sqrt (πs v y) : ℝ) : ℂ)) * -inner ℂ (Ψ y) (P o) =
            ((-2 : ℝ) : ℂ) * (((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o)) by
              push_cast; ring]
          rw [Complex.re_ofReal_mul]
        rw [this]
        ring
      simp only [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ y, 4 * ((((Real.sqrt (πs v y) : ℝ) : ℂ) * inner ℂ (Ψ y) (P o))).re =
          4 * ‖P o‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Complex.re_sum, inner_overlap, proj_inner_self P hP]
        norm_cast
      have hs2 : ∑ y, 4 * πs v y * ‖P o‖ ^ 2 = 4 * ‖P o‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum v]; ring
      unfold jn at hΨ
      rw [hs1, hs2, hΨ]
      ring
    · simp only [SampleOp.isCounted, if_true]
      refine (F4_le_add (πs u) (hpos u) Ψ _ (fun y => 2 * Real.sqrt (πs v y))
        (fun y => by positivity) fun y => ?_).trans ?_
      · rw [happ]
        refine (norm_add_le _ _).trans ?_
        rw [refl_norm P hP, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have h3 : 0 ≤ Real.sqrt (πs v y) := Real.sqrt_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hPo (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (πs v y))]
      · have := cost_le (πs v) (πs u) (fun x => (hpos v x).le) (hpos u) B hB (hmom u v)
        linarith

lemma run_bound {k : ℕ} (πs : Fin k → Ω → ℝ) (hpos : ∀ v x, 0 < πs v x)
    (hsum : ∀ v, ∑ x, πs v x = 1) (B : ℝ) (hB : 0 ≤ B)
    (hmom : ∀ u v, ∑ x, πs v x ^ 2 / πs u x ≤ B ^ 4) (ops : List (SampleOp Ω k H)) :
    ∀ Ψ : Ω → H, jn Ψ = 1 → ∀ u,
      F4 (πs u) (runOps πs ops Ψ) ≤ F4 (πs u) Ψ + 2 * B * (countedOps ops : ℝ) := by
  induction ops with
  | nil =>
    intro Ψ _ u
    simp [runOps, countedOps]
  | cons op ops ih =>
    intro Ψ hΨ u
    obtain ⟨h1, h2⟩ := step πs hpos hsum B hB hmom op Ψ hΨ
    have e : runOps πs (op :: ops) Ψ = runOps πs ops (op.apply πs Ψ) := rfl
    have ec : (countedOps (op :: ops) : ℝ) =
        (countedOps ops : ℝ) + (if op.isCounted then 1 else 0) := by
      unfold countedOps
      rw [List.countP_cons]
      push_cast
      split_ifs <;> simp
    rw [e, ec]
    have h3 := ih (op.apply πs Ψ) h1 u
    have h4 := h2 u
    by_cases hc : op.isCounted = true
    · simp only [hc, if_true] at h4 ⊢
      nlinarith
    · simp only [hc, Bool.false_eq_true, if_false] at h4 ⊢
      nlinarith

end L34Aux

open L34Aux in
theorem solution {Ω : Type*} [Fintype Ω] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (k : ℕ) (hk : k = 1 ∨ k = 2) (πs : Fin k → Ω → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hpos : ∀ v x, 0 < πs v x) (hsum : ∀ v, ∑ x, πs v x = 1)
    (hmom : ∀ u v, ∑ x, πs v x ^ 2 / πs u x ≤ B ^ 4)
    (r : Fin k) (w : H) (hw : ‖w‖ = 1) (ops : List (SampleOp Ω k H)) :
    ∀ u : Fin k,
      fourthMomentNorm (πs u) (runOps πs ops (fun x => ((Real.sqrt (πs r x) : ℝ) : ℂ) • w)) ≤
        ENNReal.ofReal (B * (1 + 2 * (countedOps ops : ℝ))) := by
  intro u
  set Ψ0 : Ω → H := fun x => ((Real.sqrt (πs r x) : ℝ) : ℂ) • w with hΨ0
  have hn : ∀ x, ‖Ψ0 x‖ = Real.sqrt (πs r x) := by
    intro x
    rw [hΨ0, norm_smul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hj : jn Ψ0 = 1 := by
    unfold jn
    simp only [hn]
    rw [← hsum r]
    exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hpos r x).le
  have hF0 : F4 (πs u) Ψ0 ≤ B := by
    unfold F4
    simp only [hn]
    have e : ∑ x, Real.sqrt (πs r x) ^ 4 / πs u x = ∑ x, πs r x ^ 2 / πs u x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hpos r x).le]
    rw [e]
    calc (∑ x, πs r x ^ 2 / πs u x) ^ (1 / 4 : ℝ) ≤ (B ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hpos u x).le)
            (hmom u r) (by norm_num)
      _ = B := by
          rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast hB (by norm_num)
  rw [fourthMomentNorm_eq (πs u) (hpos u)]
  apply ENNReal.ofReal_le_ofReal
  have := run_bound πs hpos hsum B hB hmom ops Ψ0 hj u
  nlinarith
