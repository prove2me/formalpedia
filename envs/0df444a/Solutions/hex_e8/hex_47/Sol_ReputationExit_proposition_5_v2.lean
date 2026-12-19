-- Prove2me | solution 1 for ReputationExit.proposition_5_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:23:04.947606+00:00
-- url     : https://prove2.me/submissions/2724d4a2-532b-4588-b170-b9ae6cf1678f

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_7f.hex_81.Thm_ReputationExit_assumption_3_gaussian_noise
import Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff

set_option autoImplicit false
set_option maxHeartbeats 400000



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology Asymptotics

noncomputable section

/-- A quadratic Taylor bound gives a derivative. -/
lemma hasDerivAt_of_quad {f : ℝ → ℝ} {f' x K : ℝ}
    (h : ∀ y, |f y - f x - f' * (y - x)| ≤ K * (y - x) ^ 2) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun y => f y - f x - (y - x) • f') =O[𝓝 x] (fun y => (y - x) ^ 2) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul, mul_comm (y - x)]
    exact h y
  have h2 : (fun y : ℝ => (y - x) ^ 2) =o[𝓝 x] (fun y => y - x) := by
    have := (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
      (show Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) by
        have := (continuous_id.sub continuous_const).tendsto x (f := fun y : ℝ => y - x)
        simpa using this)
    exact this
  exact h1.trans_isLittleO h2

/-- `ψ(x) = max(x,0)²`, a `C¹` function vanishing on `(-∞,0]`. -/
def psi (x : ℝ) : ℝ := max x 0 ^ 2

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := sq_nonneg _

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 0 := by
  unfold psi; rw [max_eq_right hx]; ring

lemma psi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : psi x = x ^ 2 := by
  unfold psi; rw [max_eq_left hx]

lemma psi_quad (x y : ℝ) : |psi y - psi x - 2 * max x 0 * (y - x)| ≤ 1 * (y - x) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [psi_of_nonneg hx, psi_of_nonneg hy, max_eq_left hx]
    have : y ^ 2 - x ^ 2 - 2 * x * (y - x) = (y - x) ^ 2 := by ring
    rw [this, abs_of_nonneg (sq_nonneg _)]; linarith
  · rw [psi_of_nonneg hx, psi_of_nonpos hy, max_eq_left hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonneg hy, max_eq_right hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonpos hy, max_eq_right hx]
    simp only [sub_self, mul_zero, zero_mul, abs_zero, one_mul]; exact sq_nonneg _

lemma psi_hasDeriv (x : ℝ) : HasDerivAt psi (2 * max x 0) x :=
  hasDerivAt_of_quad (psi_quad x)

lemma psi_diff : Differentiable ℝ psi := fun x => (psi_hasDeriv x).differentiableAt

lemma psi_cont : Continuous psi := psi_diff.continuous

/-- The bump `φ(v) = max(1-v²,0)²`, supported on `[-1,1]`. -/
def phi (v : ℝ) : ℝ := psi (1 - v ^ 2)

lemma phi_hasDeriv (v : ℝ) : HasDerivAt phi (2 * max (1 - v ^ 2) 0 * (-(2 * v))) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by
    have := ((hasDerivAt_pow 2 v).const_sub 1)
    simpa using this
  exact (psi_hasDeriv _).comp v h1

lemma phi_diff : Differentiable ℝ phi := fun v => (phi_hasDeriv v).differentiableAt

lemma phi_cont : Continuous phi := phi_diff.continuous

lemma phi_nonneg (v : ℝ) : 0 ≤ phi v := psi_nonneg _

lemma phi_le_one (v : ℝ) : phi v ≤ 1 := by
  unfold phi psi
  have h0 : 0 ≤ max (1 - v ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - v ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg v]) zero_le_one
  nlinarith

lemma phi_zero_of {v : ℝ} (hv : 1 ≤ |v|) : phi v = 0 := by
  unfold phi
  apply psi_of_nonpos
  have : 1 ≤ v ^ 2 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  linarith

lemma phi_ne_zero {v : ℝ} (h : phi v ≠ 0) : |v| < 1 := by
  by_contra h'
  exact h (phi_zero_of (not_lt.1 h'))

lemma phi_ge {v : ℝ} (hv : |v| ≤ 1 / 2) : 9 / 16 ≤ phi v := by
  unfold phi
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  rw [psi_of_nonneg (by linarith)]
  nlinarith

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology

noncomputable section

/-- Distance of the `n`-th bump from `1/4`. -/
def tt (n : ℕ) : ℝ := (1 / 4) ^ (n + 2)

/-- Half-width of the `n`-th bump. -/
def sg (κ : ℝ) (n : ℕ) : ℝ := κ * (1 / 64) ^ (n + 2)

/-- Centre of the `n`-th bump. -/
def zz (n : ℕ) : ℝ := 1 / 4 + tt n

/-- The `n`-th bump: height `σ_n A`, half-width `σ_n`. -/
def bump (A κ : ℝ) (n : ℕ) (x : ℝ) : ℝ := sg κ n * A * phi ((x - zz n) / sg κ n)

/-- Sum of the bumps accumulating at `1/4`. -/
def BB (A κ : ℝ) (x : ℝ) : ℝ := ∑' n, bump A κ n x

lemma tt_pos (n : ℕ) : 0 < tt n := by unfold tt; positivity

lemma tt_le (n : ℕ) : tt n ≤ 1 / 16 := by
  unfold tt
  calc (1 / 4 : ℝ) ^ (n + 2) ≤ (1 / 4) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

lemma tt_lt {m n : ℕ} (h : n < m) : tt m ≤ tt n / 4 := by
  unfold tt
  calc (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4) ^ (n + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (1 / 4) ^ (n + 2) / 4 := by rw [pow_succ]; ring

lemma sg_eq (κ : ℝ) (n : ℕ) : sg κ n = κ * tt n ^ 3 := by
  unfold sg tt
  rw [← pow_mul, mul_comm (n + 2) 3, pow_mul]; norm_num

section
variable {A κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A)

include hκ0 in
lemma sg_pos (n : ℕ) : 0 < sg κ n := by unfold sg; positivity

include hκ0 hκ1 in
lemma sg_le (n : ℕ) : sg κ n ≤ tt n / 256 := by
  rw [sg_eq]
  have h1 := tt_pos n
  have h2 := tt_le n
  have h3 : tt n ^ 2 ≤ 1 / 256 := by nlinarith
  have : κ * tt n ^ 3 ≤ 1 * tt n ^ 3 := mul_le_mul_of_nonneg_right hκ1 (by positivity)
  nlinarith

include hκ0 in
lemma bump_supp {n : ℕ} {x : ℝ} (h : bump A κ n x ≠ 0) : |x - zz n| < sg κ n := by
  have hp : phi ((x - zz n) / sg κ n) ≠ 0 := by
    intro h0; apply h; unfold bump; rw [h0, mul_zero]
  have := phi_ne_zero hp
  rw [abs_div, abs_of_pos (sg_pos hκ0 n), div_lt_one (sg_pos hκ0 n)] at this
  exact this

include hκ0 hA in
lemma bump_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bump A κ n x :=
  mul_nonneg (mul_nonneg (sg_pos hκ0 n).le hA) (phi_nonneg _)

include hκ0 hA in
lemma bump_le (n : ℕ) (x : ℝ) : bump A κ n x ≤ sg κ n * A :=
  mul_le_of_le_one_right (mul_nonneg (sg_pos hκ0 n).le hA) (phi_le_one _)

include hκ0 in
lemma bump_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (bump A κ n) (sg κ n * A *
      (2 * max (1 - ((x - zz n) / sg κ n) ^ 2) 0 * (-(2 * ((x - zz n) / sg κ n))) *
        (1 / sg κ n))) x := by
  have h1 : HasDerivAt (fun x => (x - zz n) / sg κ n) (1 / sg κ n) x := by
    simpa using ((hasDerivAt_id x).sub_const (zz n)).div_const (sg κ n)
  have h2 := (phi_hasDeriv ((x - zz n) / sg κ n)).comp x h1
  have h3 := h2.const_mul (sg κ n * A)
  have e : bump A κ n = fun x => sg κ n * A * (phi ∘ fun x => (x - zz n) / sg κ n) x := by
    funext y; rfl
  rw [e]
  exact h3

include hκ0 in
lemma bump_diff (n : ℕ) : Differentiable ℝ (bump A κ n) :=
  fun x => (bump_hasDeriv hκ0 n x).differentiableAt

include hκ0 hκ1 in
/-- Near the centre of the `n`-th bump, no other bump is active. -/
lemma bump_other {n m : ℕ} (hmn : m ≠ n) {x : ℝ} (hx : |x - zz n| < tt n / 4) :
    bump A κ m x = 0 := by
  by_contra h
  have hm := bump_supp hκ0 h
  have hsm := sg_le hκ0 hκ1 m
  have hn0 := tt_pos n
  have hm0 := tt_pos m
  have e : zz n - zz m = tt n - tt m := by unfold zz; ring
  have hd : |tt n - tt m| < tt n / 4 + tt m / 256 := by
    rw [← e]
    calc |zz n - zz m| = |(x - zz m) - (x - zz n)| := by ring_nf
      _ ≤ |x - zz m| + |x - zz n| := abs_sub _ _
      _ < tt m / 256 + tt n / 4 := by linarith
      _ = tt n / 4 + tt m / 256 := by ring
  rcases lt_or_gt_of_ne hmn with h' | h'
  · have := tt_lt h'
    rw [abs_of_nonpos (by linarith)] at hd
    linarith
  · have := tt_lt h'
    rw [abs_of_nonneg (by linarith)] at hd
    linarith

include hκ0 hκ1 in
lemma BB_eq {n : ℕ} {x : ℝ} (hx : |x - zz n| < tt n / 4) : BB A κ x = bump A κ n x :=
  tsum_eq_single n fun m hm => bump_other hκ0 hκ1 hm hx

lemma BB_zero {x : ℝ} (h : ∀ n, bump A κ n x = 0) : BB A κ x = 0 := by
  unfold BB; simp [h]

include hκ0 hA in
lemma BB_nonneg (x : ℝ) : 0 ≤ BB A κ x := tsum_nonneg fun n => bump_nonneg hκ0 hA n x

include hκ0 hκ1 hA in
/-- The bumps are `O((x-1/4)²)`. -/
lemma BB_quad (x : ℝ) : BB A κ x ≤ κ * A * (x - 1 / 4) ^ 2 := by
  by_cases h : ∃ n, bump A κ n x ≠ 0
  · obtain ⟨n, hn⟩ := h
    have hs := bump_supp hκ0 hn
    have hsl := sg_le hκ0 hκ1 n
    have hn0 := tt_pos n
    rw [BB_eq hκ0 hκ1 (lt_of_lt_of_le hs (by linarith))]
    have h1 := bump_le hκ0 hA n x
    have h2 : tt n / 2 ≤ x - 1 / 4 := by
      have := (abs_lt.1 hs).1
      unfold zz at this; linarith
    have h3 : tt n ^ 2 / 4 ≤ (x - 1 / 4) ^ 2 := by nlinarith
    have h4 : sg κ n * A ≤ κ * A * (x - 1 / 4) ^ 2 := by
      rw [sg_eq]
      have := tt_le n
      have h5 : tt n ^ 3 ≤ tt n ^ 2 / 4 := by nlinarith
      have h6 : 0 ≤ κ * A := mul_nonneg hκ0.le hA
      nlinarith
    linarith
  · push Not at h
    rw [BB_zero h]
    have := mul_nonneg (mul_nonneg hκ0.le hA) (sq_nonneg (x - 1 / 4))
    linarith

include hκ0 hκ1 hA in
lemma BB_le (x : ℝ) : BB A κ x ≤ κ * A := by
  by_cases h : ∃ n, bump A κ n x ≠ 0
  · obtain ⟨n, hn⟩ := h
    have hs := bump_supp hκ0 hn
    have hsl := sg_le hκ0 hκ1 n
    have hn0 := tt_pos n
    rw [BB_eq hκ0 hκ1 (lt_of_lt_of_le hs (by linarith))]
    have h1 := bump_le hκ0 hA n x
    have : sg κ n ≤ κ := by
      unfold sg
      have : (1 / 64 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    nlinarith
  · push Not at h
    rw [BB_zero h]; exact mul_nonneg hκ0.le hA

include hκ0 hκ1 in
lemma BB_supp {x : ℝ} (h : BB A κ x ≠ 0) : 1 / 4 < x ∧ x < 1 / 2 := by
  by_cases h' : ∃ n, bump A κ n x ≠ 0
  · obtain ⟨n, hn⟩ := h'
    have hs := bump_supp hκ0 hn
    have hsl := sg_le hκ0 hκ1 n
    have hn0 := tt_pos n
    have := tt_le n
    have := abs_lt.1 hs
    unfold zz at this
    constructor <;> linarith
  · push Not at h'
    exact absurd (BB_zero h') h

include hκ0 hκ1 hA in
lemma BB_hasDeriv_quarter : HasDerivAt (BB A κ) 0 (1 / 4) := by
  have h0 : BB A κ (1 / 4) = 0 := by
    have := BB_quad hκ0 hκ1 hA (A := A) (1 / 4)
    have := BB_nonneg hκ0 hA (A := A) (κ := κ) (1 / 4)
    simp at *; linarith
  refine hasDerivAt_of_quad (K := κ * A) fun y => ?_
  rw [h0, sub_zero, zero_mul, sub_zero, abs_of_nonneg (BB_nonneg hκ0 hA y)]
  exact BB_quad hκ0 hκ1 hA y

include hκ0 hκ1 hA in
lemma BB_diff : Differentiable ℝ (BB A κ) := by
  intro x
  by_cases hx : x = 1 / 4
  · rw [hx]; exact (BB_hasDeriv_quarter hκ0 hκ1 hA).differentiableAt
  have hd : 0 < |x - 1 / 4| := abs_pos.2 (sub_ne_zero.2 hx)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, tt N < |x - 1 / 4| / 4 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < |x - 1 / 4| / 4 by positivity)
      (show (1 / 4 : ℝ) < 1 by norm_num)
    refine ⟨N, lt_of_le_of_lt ?_ hN⟩
    unfold tt
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hev : (fun y => ∑ n ∈ Finset.range N, bump A κ n y) =ᶠ[𝓝 x] BB A κ := by
    have hball : Metric.ball x (|x - 1 / 4| / 2) ∈ 𝓝 x := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    symm
    refine tsum_eq_sum fun m hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    by_contra h
    have hs := bump_supp hκ0 h
    have hsl := sg_le hκ0 hκ1 m
    have htm : tt m ≤ tt N := by
      unfold tt; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hm0 := tt_pos m
    have h1 : |y - 1 / 4| ≤ 2 * tt m := by
      have : y - 1 / 4 = (y - zz m) + tt m := by unfold zz; ring
      rw [this]
      calc |(y - zz m) + tt m| ≤ |y - zz m| + |tt m| := abs_add_le _ _
        _ ≤ 2 * tt m := by rw [abs_of_pos hm0]; linarith
    have h2 : |x - 1 / 4| ≤ |y - 1 / 4| + |y - x| := by
      calc |x - 1 / 4| = |(y - 1 / 4) - (y - x)| := by ring_nf
        _ ≤ |y - 1 / 4| + |y - x| := abs_sub _ _
    linarith
  have hfin : DifferentiableAt ℝ (fun y => ∑ n ∈ Finset.range N, bump A κ n y) x := by
    have : Differentiable ℝ (fun y => ∑ n ∈ Finset.range N, bump A κ n y) :=
      Differentiable.fun_sum fun n _ => bump_diff hκ0 n
    exact this x
  exact hfin.congr_of_eventuallyEq hev.symm

include hκ0 hκ1 hA in
lemma BB_cont : Continuous (BB A κ) := (BB_diff hκ0 hκ1 hA).continuous

include hκ0 hκ1 hA in
lemma BB_int : Integrable (BB A κ) := by
  refine (BB_cont hκ0 hκ1 hA).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)) fun x hx => ?_
  by_contra h
  have := BB_supp hκ0 hκ1 h
  exact hx ⟨this.1.le, this.2.le⟩

end

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology

noncomputable section

/-- A plateau: `1` on `[-3/2, 5/2]`, with quadratic-reciprocal tails; symmetric about `1/2`. -/
def base (x : ℝ) : ℝ := 1 / (1 + psi (x - 5 / 2) + psi (-x - 3 / 2))

lemma base_den_pos (x : ℝ) : 0 < 1 + psi (x - 5 / 2) + psi (-x - 3 / 2) := by
  have := psi_nonneg (x - 5 / 2); have := psi_nonneg (-x - 3 / 2); linarith

lemma base_pos (x : ℝ) : 0 < base x := one_div_pos.2 (base_den_pos x)

lemma base_le_one (x : ℝ) : base x ≤ 1 := by
  unfold base
  rw [div_le_one (base_den_pos x)]
  have := psi_nonneg (x - 5 / 2); have := psi_nonneg (-x - 3 / 2); linarith

lemma base_eq_one {x : ℝ} (h1 : -3 / 2 ≤ x) (h2 : x ≤ 5 / 2) : base x = 1 := by
  unfold base
  rw [psi_of_nonpos (by linarith), psi_of_nonpos (by linarith)]; norm_num

lemma base_symm (x : ℝ) : base (1 - x) = base x := by
  unfold base
  rw [show 1 - x - 5 / 2 = -x - 3 / 2 by ring, show -(1 - x) - 3 / 2 = x - 5 / 2 by ring]
  ring

lemma base_diff : Differentiable ℝ base := by
  have h : Differentiable ℝ (fun x : ℝ => 1 + psi (x - 5 / 2) + psi (-x - 3 / 2)) :=
    ((differentiable_const _).add (psi_diff.comp (differentiable_id.sub_const _))).add
      (psi_diff.comp (differentiable_id.neg.sub_const _))
  have h2 : Differentiable ℝ (fun x : ℝ => 1 / (1 + psi (x - 5 / 2) + psi (-x - 3 / 2))) :=
    fun x => ((differentiableAt_const _).div (h x) (base_den_pos x).ne')
  exact h2

lemma base_le (x : ℝ) : base x ≤ 9 / (1 + (x - 1 / 2) ^ 2) := by
  unfold base
  rw [div_le_div_iff₀ (base_den_pos x) (by positivity)]
  have hp1 := psi_nonneg (x - 5 / 2); have hp2 := psi_nonneg (-x - 3 / 2)
  rcases le_total x (5 / 2) with h | h
  · rcases le_total (-3 / 2) x with h' | h'
    · nlinarith
    · rw [psi_of_nonneg (show 0 ≤ -x - 3 / 2 by linarith)]
      nlinarith
  · rw [psi_of_nonneg (show 0 ≤ x - 5 / 2 by linarith)]
    nlinarith

lemma base_int : Integrable base := by
  have h : Integrable (fun x : ℝ => 9 * (1 + (x - 1 / 2) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right (1 / 2)).const_mul 9
  refine h.mono' base_diff.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (base_pos x)]
  have := base_le x
  rw [div_eq_mul_inv] at this; exact this

/-- The unnormalized prior: plateau plus bumps accumulating at `1/4` and (mirrored) at `3/4`. -/
def ff (A κ : ℝ) (x : ℝ) : ℝ := base x + BB A κ x + BB A κ (1 - x)

/-- The prior density. -/
def pp (A κ : ℝ) (x : ℝ) : ℝ := ff A κ x / ∫ y, ff A κ y

section
variable {A κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A)

include hκ0 hA in
lemma ff_pos (x : ℝ) : 0 < ff A κ x := by
  unfold ff
  have := base_pos x; have := BB_nonneg hκ0 hA (A := A) x
  have := BB_nonneg hκ0 hA (A := A) (1 - x); linarith

include hκ0 hκ1 hA in
lemma ff_le (x : ℝ) : ff A κ x ≤ 1 + 2 * (κ * A) := by
  unfold ff
  have := base_le_one x; have := BB_le hκ0 hκ1 hA x
  have := BB_le hκ0 hκ1 hA (1 - x); linarith

lemma ff_symm (x : ℝ) : ff A κ (1 - x) = ff A κ x := by
  unfold ff; rw [base_symm, show 1 - (1 - x) = x by ring]; ring

include hκ0 hκ1 hA in
lemma ff_diff : Differentiable ℝ (ff A κ) :=
  (base_diff.add (BB_diff hκ0 hκ1 hA)).add
    ((BB_diff hκ0 hκ1 hA).comp ((differentiable_const 1).sub differentiable_id))

include hκ0 hκ1 hA in
lemma ff_int : Integrable (ff A κ) := by
  have h2 : Integrable (fun x => BB A κ (1 - x)) := by
    have := (BB_int hκ0 hκ1 hA).comp_sub_left 1
    exact this
  exact (base_int.add (BB_int hκ0 hκ1 hA)).add h2

include hκ0 hκ1 hA in
lemma ff_int_pos : 0 < ∫ y, ff A κ y := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (ff_pos hκ0 hA x).le) (ff_int hκ0 hκ1 hA)]
  have : Function.support (ff A κ) = univ := by
    ext x; simp [(ff_pos hκ0 hA x).ne']
  rw [this]; simp

include hκ0 hκ1 hA in
/-- The prior satisfies the hypotheses of Assumption 3 for normal noise. -/
lemma pp_props : Differentiable ℝ (pp A κ) ∧ (∀ θ, 0 < pp A κ θ) ∧
    BddAbove (Set.range (pp A κ)) ∧ Integrable (pp A κ) ∧ ∫ θ, pp A κ θ = 1 ∧
    (∀ x, pp A κ (1 / 2 + x) = pp A κ (1 / 2 - x)) := by
  have hI := ff_int_pos hκ0 hκ1 hA
  refine ⟨(ff_diff hκ0 hκ1 hA).div_const _, fun θ => div_pos (ff_pos hκ0 hA θ) hI,
    ⟨(1 + 2 * (κ * A)) / ∫ y, ff A κ y, ?_⟩, (ff_int hκ0 hκ1 hA).div_const _, ?_, fun x => ?_⟩
  · rintro _ ⟨θ, rfl⟩
    exact div_le_div_of_nonneg_right (ff_le hκ0 hκ1 hA θ) hI.le
  · unfold pp; rw [integral_div]; exact div_self hI.ne'
  · unfold pp
    rw [show 1 / 2 - x = 1 - (1 / 2 + x) by ring, ff_symm]

end

end

end ReputationExit.PB



namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology P5

noncomputable section

/-- The standard normal density. -/
def qG (e : ℝ) : ℝ := Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)

lemma sq2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)

lemma one_le_sq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

lemma qG_pos (e : ℝ) : 0 < qG e := div_pos (Real.exp_pos _) sq2pi_pos

lemma qG_cont : Continuous qG :=
  (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _

lemma qG_le_one (e : ℝ) : qG e ≤ 1 := by
  unfold qG
  rw [div_le_one sq2pi_pos]
  have : Real.exp (-(e ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg e])
  linarith [one_le_sq2pi]

lemma qG_eq (e : ℝ) : qG e = Real.exp (-(1 / 2) * e ^ 2) / Real.sqrt (2 * Real.pi) := by
  unfold qG; congr 2; ring

lemma qG_int : Integrable qG := by
  have := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).div_const
    (Real.sqrt (2 * Real.pi))
  refine this.congr (Eventually.of_forall fun e => ?_)
  simp only; rw [qG_eq]

lemma qG_one : ∫ e, qG e = 1 := by
  simp_rw [qG_eq]
  rw [integral_div, integral_gaussian]
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self sq2pi_pos.ne'

lemma qG_anti {w T : ℝ} (h : |w| ≤ T) : qG T ≤ qG w := by
  unfold qG
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) sq2pi_pos.le
  have : w ^ 2 ≤ T ^ 2 := by
    have h0 : 0 ≤ T := (abs_nonneg w).trans h
    rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) h 2
  linarith

lemma poly_le_exp (e : ℝ) : (1 + e ^ 2) ^ 2 * (1 + |e|) ≤ 432 * Real.exp (e ^ 2 / 2) := by
  set t := e ^ 2 / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : (1 + t / 3) ^ 3 ≤ Real.exp t := by
    have := Real.add_one_le_exp (t / 3)
    have h2 : (t / 3 + 1) ^ 3 ≤ Real.exp (t / 3) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    rw [← Real.exp_nat_mul] at h2
    have e3 : ((3 : ℕ) : ℝ) * (t / 3) = t := by push_cast; ring
    rw [e3] at h2
    linarith [show (1 + t / 3) ^ 3 = (t / 3 + 1) ^ 3 by ring]
  have habs : |e| ≤ 1 + e ^ 2 := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have he2 : e ^ 2 = 2 * t := by rw [ht]; ring
  have hA : (1 + e ^ 2) ^ 2 * (1 + |e|) ≤ 2 * (1 + 2 * t) ^ 3 := by
    rw [← he2]
    have h0 : 0 ≤ (1 + e ^ 2) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + |e| ≤ 2 * (1 + e ^ 2) by linarith) h0
    nlinarith
  have hB : (1 + 2 * t) ^ 3 ≤ 216 * (1 + t / 3) ^ 3 := by
    have : 1 + 2 * t ≤ 6 * (1 + t / 3) := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) this 3
    nlinarith
  nlinarith

lemma qG_decay (e : ℝ) : qG e * (1 + e ^ 2) ^ 2 ≤ 432 := by
  have hp := poly_le_exp e
  have hx : Real.exp (e ^ 2 / 2) * Real.exp (-(e ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]; simp [show e ^ 2 / 2 + -e ^ 2 / 2 = 0 by ring]
  have hq : qG e ≤ Real.exp (-(e ^ 2) / 2) := by
    unfold qG; rw [div_le_iff₀ sq2pi_pos]
    have := Real.exp_pos (-(e ^ 2) / 2)
    nlinarith [one_le_sq2pi]
  have hE := Real.exp_pos (-(e ^ 2) / 2)
  have h1 : (1 + e ^ 2) ^ 2 ≤ (1 + e ^ 2) ^ 2 * (1 + |e|) := by
    have : 0 ≤ (1 + e ^ 2) ^ 2 * |e| := by positivity
    nlinarith
  calc qG e * (1 + e ^ 2) ^ 2 ≤ Real.exp (-(e ^ 2) / 2) * (432 * Real.exp (e ^ 2 / 2)) :=
        mul_le_mul hq (h1.trans hp) (by positivity) hE.le
    _ = 432 := by rw [mul_comm, mul_assoc, hx, mul_one]

/-- Tail bound: `q(w) ≤ 432 / (T² (1 + w²))` when `|w| ≥ T > 0`. -/
lemma qG_tail {w T : ℝ} (hT : 0 < T) (hw : T ≤ |w|) :
    qG w ≤ 432 / (T ^ 2 * (1 + w ^ 2)) := by
  have hd := qG_decay w
  have h1 : T ^ 2 ≤ w ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ hT.le hw 2
  have h2 : T ^ 2 * (1 + w ^ 2) ≤ (1 + w ^ 2) ^ 2 := by nlinarith [sq_nonneg w]
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 (qG_pos w).le
  linarith

lemma Qc_top' : Tendsto (Qc qG) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := qG) (s := fun t : ℝ => Iic t)
    (fun t => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact qG_int.integrableOn)
  rw [iUnion_Iic, setIntegral_univ, qG_one] at h
  exact h

lemma Qc_bot' : Tendsto (Qc qG) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma exists_U : ∃ U : ℝ, 0 < U ∧ Qc qG (-U) < 1 / 5 ∧ 1 / 2 < Qc qG U := by
  obtain ⟨a, ha⟩ := (Qc_bot'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 5 by norm_num))).exists_forall_of_atBot
  obtain ⟨b, hb⟩ := (Qc_top'.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  refine ⟨max (max (-a) b) 1, by positivity, ha _ ?_, hb _ ?_⟩
  · have : -a ≤ max (max (-a) b) 1 := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  · exact (le_max_right _ _).trans (le_max_left _ _)

/-! ### Kernel integrals -/

lemma qG_Ici (u : ℝ) : ∫ e in Ici u, qG e = 1 - Qc qG u := by
  unfold Qc
  rw [integral_Ici_eq_integral_Ioi]
  have := integral_add_compl (μ := volume) (measurableSet_Iic (a := u)) qG_int
  rw [compl_Iic, qG_one] at this
  linarith

section
variable {ς : ℝ} (hς : 0 < ς)

include hς in
lemma ker_int (y : ℝ) : Integrable (fun t => qG ((y - t) / ς)) :=
  (qG_int.comp_div hς.ne').comp_sub_left y

include hς in
lemma ker_total (y : ℝ) : ∫ t, qG ((y - t) / ς) = ς := by
  rw [integral_sub_left_eq_self (fun s => qG (s / ς)) (volume : Measure ℝ) y,
    Measure.integral_comp_div, abs_of_pos hς, smul_eq_mul, qG_one, mul_one]

include hς in
lemma ker_Iic (y θ : ℝ) :
    ∫ t in Iic θ, qG ((y - t) / ς) = ς * (1 - Qc qG ((y - θ) / ς)) := by
  set u := (y - θ) / ς
  have e1 : ∫ t in Iic θ, qG ((y - t) / ς) = ∫ t, (Ici u).indicator qG ((y - t) / ς) := by
    rw [← integral_indicator measurableSet_Iic]
    congr 1; ext t
    have hiff : t ∈ Iic θ ↔ (y - t) / ς ∈ Ici u := by
      simp only [mem_Iic, mem_Ici, u]
      rw [div_le_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    by_cases ht : t ∈ Iic θ
    · rw [indicator_of_mem ht, indicator_of_mem (hiff.1 ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hiff.2 h))]
  rw [e1, integral_sub_left_eq_self (fun s => (Ici u).indicator qG (s / ς)) (volume : Measure ℝ) y,
    Measure.integral_comp_div, abs_of_pos hς, smul_eq_mul, integral_indicator measurableSet_Ici,
    qG_Ici]

include hς in
lemma ker_inv_int (y : ℝ) : ∫ t, (1 + ((y - t) / ς) ^ 2)⁻¹ = ς * Real.pi := by
  rw [integral_sub_left_eq_self (fun s => (1 + (s / ς) ^ 2)⁻¹) (volume : Measure ℝ) y,
    Measure.integral_comp_div (fun s => (1 + s ^ 2)⁻¹), abs_of_pos hς, smul_eq_mul,
    integral_univ_inv_one_add_sq]

include hς in
lemma ker_inv_integrable (y : ℝ) : Integrable (fun t => (1 + ((y - t) / ς) ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq.comp_div hς.ne').comp_sub_left y

end

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology P5

noncomputable section

section
variable {A κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hκA : κ * A ≤ 1) (n : ℕ)

/-- The remainder of the prior after removing the plateau and the `n`-th bump. -/
def rr (A κ : ℝ) (n : ℕ) (t : ℝ) : ℝ := ff A κ t - 1 - bump A κ n t

include hκ0 hκ1 in
lemma rr_zero {t : ℝ} (ht : |t - zz n| < tt n / 4) : rr A κ n t = 0 := by
  have hT := tt_pos n
  have hT1 := tt_le n
  have h := abs_lt.1 ht
  have hz : zz n = 1 / 4 + tt n := rfl
  unfold rr ff
  rw [base_eq_one (by linarith) (by linarith), BB_eq hκ0 hκ1 ht]
  have h0 : BB A κ (1 - t) = 0 := by
    by_contra h'
    have := BB_supp hκ0 hκ1 h'
    linarith
  rw [h0]; ring

include hκ0 hκ1 hA hκA in
lemma rr_abs (t : ℝ) : |rr A κ n t| ≤ 4 := by
  unfold rr ff
  have h1 := base_pos t; have h2 := base_le_one t
  have h3 := BB_nonneg hκ0 hA (A := A) (κ := κ) t; have h4 := BB_le hκ0 hκ1 hA (A := A) t
  have h5 := BB_nonneg hκ0 hA (A := A) (κ := κ) (1 - t); have h6 := BB_le hκ0 hκ1 hA (A := A) (1 - t)
  have h7 := bump_nonneg hκ0 hA (A := A) n t
  have h8 := bump_le hκ0 hA (A := A) n t
  have h9 : sg κ n ≤ κ := by
    unfold sg
    have : (1 / 64 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have h10 : sg κ n * A ≤ 1 := by nlinarith
  rw [abs_le]; constructor <;> linarith

include hκ0 hκ1 hA in
lemma rr_cont : Continuous (rr A κ n) :=
  ((ff_diff hκ0 hκ1 hA).continuous.sub continuous_const).sub (bump_diff hκ0 n).continuous

include hκ0 hκ1 hA hκA in
/-- Pointwise domination of the remainder term away from the bump. -/
lemma rr_ker_le {y : ℝ} (hy : |y - zz n| ≤ tt n / 8) (t : ℝ) :
    |rr A κ n t| * qG ((y - t) / sg κ n) ≤
      110592 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹ := by
  have hς := sg_pos hκ0 n
  have hT := tt_pos n
  by_cases ht : |t - zz n| < tt n / 4
  · rw [rr_zero hκ0 hκ1 n ht, abs_zero, zero_mul]; positivity
  · push Not at ht
    have hyt : tt n / 8 ≤ |y - t| := by
      have : |t - zz n| ≤ |y - t| + |y - zz n| := by
        calc |t - zz n| = |(y - zz n) - (y - t)| := by ring_nf
          _ ≤ |y - zz n| + |y - t| := abs_sub _ _
          _ = |y - t| + |y - zz n| := by ring
      linarith
    have hw : tt n / (8 * sg κ n) ≤ |(y - t) / sg κ n| := by
      rw [abs_div, abs_of_pos hς, div_le_div_iff₀ (by positivity) hς]
      nlinarith
    have hq := qG_tail (by positivity) hw
    have hr := rr_abs hκ0 hκ1 hA hκA n t
    have hq0 := (qG_pos ((y - t) / sg κ n)).le
    have e : 432 / ((tt n / (8 * sg κ n)) ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)) =
        27648 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹ := by
      field_simp; ring
    rw [e] at hq
    have hpos : 0 ≤ 27648 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹ := by
      positivity
    calc |rr A κ n t| * qG ((y - t) / sg κ n)
        ≤ 4 * (27648 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹) :=
          mul_le_mul hr hq hq0 (by norm_num)
      _ = 110592 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹ := by ring

include hκ0 hκ1 hA hκA in
lemma rr_ker_int (y : ℝ) : Integrable (fun t => rr A κ n t * qG ((y - t) / sg κ n)) :=
  (ker_int (sg_pos hκ0 n) y).bdd_mul (c := 4) (rr_cont hκ0 hκ1 hA n).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact rr_abs hκ0 hκ1 hA hκA n t)

include hκ0 hκ1 hA hκA in
/-- The total error bound. -/
lemma rr_err {y : ℝ} (hy : |y - zz n| ≤ tt n / 8) (s : Set ℝ) (hs : MeasurableSet s) :
    |∫ t in s, rr A κ n t * qG ((y - t) / sg κ n)| ≤
      110592 * sg κ n ^ 2 / tt n ^ 2 * (sg κ n * Real.pi) := by
  have hς := sg_pos hκ0 n
  have hI := rr_ker_int hκ0 hκ1 hA hκA n y
  have hB : Integrable (fun t => 110592 * sg κ n ^ 2 / tt n ^ 2 *
      (1 + ((y - t) / sg κ n) ^ 2)⁻¹) := (ker_inv_integrable hς y).const_mul _
  calc |∫ t in s, rr A κ n t * qG ((y - t) / sg κ n)|
      ≤ ∫ t in s, |rr A κ n t * qG ((y - t) / sg κ n)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |rr A κ n t * qG ((y - t) / sg κ n)| :=
        setIntegral_le_integral hI.abs (Eventually.of_forall fun t => abs_nonneg _)
    _ ≤ ∫ t, 110592 * sg κ n ^ 2 / tt n ^ 2 * (1 + ((y - t) / sg κ n) ^ 2)⁻¹ := by
        refine integral_mono hI.abs hB fun t => ?_
        rw [abs_mul, abs_of_pos (qG_pos _)]
        exact rr_ker_le hκ0 hκ1 hA hκA n hy t
    _ = 110592 * sg κ n ^ 2 / tt n ^ 2 * (sg κ n * Real.pi) := by
        rw [integral_const_mul, ker_inv_int hς]

include hκ0 hA in
lemma bump_ker_int (y : ℝ) : Integrable (fun t => bump A κ n t * qG ((y - t) / sg κ n)) :=
  (ker_int (sg_pos hκ0 n) y).bdd_mul (c := sg κ n * A) (bump_diff hκ0 n).continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg hκ0 hA n t)]; exact bump_le hκ0 hA n t)

include hκ0 hA in
lemma bump_ker_upper (y : ℝ) :
    ∫ t, bump A κ n t * qG ((y - t) / sg κ n) ≤ sg κ n ^ 2 * A := by
  have hς := sg_pos hκ0 n
  calc ∫ t, bump A κ n t * qG ((y - t) / sg κ n) ≤ ∫ t, sg κ n * A * qG ((y - t) / sg κ n) :=
        integral_mono (bump_ker_int hκ0 hA n y) ((ker_int hς y).const_mul _) fun t =>
          mul_le_mul_of_nonneg_right (bump_le hκ0 hA n t) (qG_pos _).le
    _ = sg κ n ^ 2 * A := by rw [integral_const_mul, ker_total hς]; ring

include hκ0 hA in
lemma bump_ker_lower {y W : ℝ} (hy : |y - zz n| ≤ (W - 1 / 2) * sg κ n) :
    sg κ n ^ 2 * (A * (9 / 16) * qG W) ≤ ∫ t, bump A κ n t * qG ((y - t) / sg κ n) := by
  have hς := sg_pos hκ0 n
  set I := Icc (zz n - sg κ n / 2) (zz n + sg κ n / 2) with hI
  have hnn : ∀ t, 0 ≤ bump A κ n t * qG ((y - t) / sg κ n) := fun t =>
    mul_nonneg (bump_nonneg hκ0 hA n t) (qG_pos _).le
  have h1 : ∫ t in I, bump A κ n t * qG ((y - t) / sg κ n) ≤
      ∫ t, bump A κ n t * qG ((y - t) / sg κ n) :=
    setIntegral_le_integral (bump_ker_int hκ0 hA n y) (Eventually.of_forall hnn)
  have h2 : ∫ t in I, sg κ n * A * (9 / 16) * qG W ≤
      ∫ t in I, bump A κ n t * qG ((y - t) / sg κ n) := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hI, Real.volume_Icc]; simp))
      (bump_ker_int hκ0 hA n y).integrableOn measurableSet_Icc fun t ht => ?_
    have ht' : |t - zz n| ≤ sg κ n / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hφ : 9 / 16 ≤ phi ((t - zz n) / sg κ n) := by
      apply phi_ge
      rw [abs_div, abs_of_pos hς, div_le_iff₀ hς]; linarith
    have hb : sg κ n * A * (9 / 16) ≤ bump A κ n t := by
      unfold bump
      exact mul_le_mul_of_nonneg_left hφ (mul_nonneg hς.le hA)
    have hw : |(y - t) / sg κ n| ≤ W := by
      rw [abs_div, abs_of_pos hς, div_le_iff₀ hς]
      have : |y - t| ≤ |y - zz n| + |t - zz n| := by
        calc |y - t| = |(y - zz n) - (t - zz n)| := by ring_nf
          _ ≤ |y - zz n| + |t - zz n| := abs_sub _ _
      nlinarith
    have hqW := qG_anti hw
    exact mul_le_mul hb hqW (qG_pos W).le (bump_nonneg hκ0 hA n t)
  have h3 : ∫ t in I, sg κ n * A * (9 / 16) * qG W = sg κ n * (sg κ n * A * (9 / 16) * qG W) := by
    rw [setIntegral_const, hI, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  rw [h3] at h2
  nlinarith

include hκ0 in
lemma bump_Iic_low {y θ : ℝ} (hθ : θ ≤ zz n - sg κ n) :
    ∫ t in Iic θ, bump A κ n t * qG ((y - t) / sg κ n) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : bump A κ n t = 0 := by
    by_contra h
    have := abs_lt.1 (bump_supp hκ0 h)
    have : t ≤ θ := ht
    linarith
  rw [this, zero_mul]

include hκ0 in
lemma bump_Iic_high {y θ : ℝ} (hθ : zz n + sg κ n ≤ θ) :
    ∫ t in Iic θ, bump A κ n t * qG ((y - t) / sg κ n) =
      ∫ t, bump A κ n t * qG ((y - t) / sg κ n) := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have : bump A κ n t = 0 := by
    by_contra h
    have := abs_lt.1 (bump_supp hκ0 h)
    have : θ < t := not_le.1 ht
    linarith
  rw [this, zero_mul]

include hκ0 hκ1 hA hκA in
/-- Decomposition of the unnormalized posterior mass. -/
lemma decomp (y : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ t in s, ff A κ t * qG ((y - t) / sg κ n) =
      (∫ t in s, qG ((y - t) / sg κ n)) + (∫ t in s, bump A κ n t * qG ((y - t) / sg κ n)) +
        ∫ t in s, rr A κ n t * qG ((y - t) / sg κ n) := by
  have hς := sg_pos hκ0 n
  have e : ∀ t, ff A κ t * qG ((y - t) / sg κ n) = qG ((y - t) / sg κ n) +
      bump A κ n t * qG ((y - t) / sg κ n) + rr A κ n t * qG ((y - t) / sg κ n) := fun t => by
    unfold rr; ring
  simp_rw [e]
  have h1 : IntegrableOn (fun t => qG ((y - t) / sg κ n)) s := (ker_int hς y).integrableOn
  have h2 : IntegrableOn (fun t => bump A κ n t * qG ((y - t) / sg κ n)) s :=
    (bump_ker_int hκ0 hA n y).integrableOn
  have h3 : IntegrableOn (fun t => rr A κ n t * qG ((y - t) / sg κ n)) s :=
    (rr_ker_int hκ0 hκ1 hA hκA n y).integrableOn
  have h12 : IntegrableOn (fun t => qG ((y - t) / sg κ n) +
      bump A κ n t * qG ((y - t) / sg κ n)) s := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2]

end

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology P5

noncomputable section

/-- The counterexample game: normal noise, bumped prior symmetric about `μ = 1/2`. -/
def GB (A κ : ℝ) : RegimeGame := ⟨1, one_pos, fun x => x, 1 / 2, pp A κ, qG⟩

section
variable {A κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hκA : κ * A ≤ 1) (n : ℕ)

include hκ0 hκ1 hA in
/-- `F_θ(θ|y)` as a ratio of unnormalized prior integrals. -/
lemma cdf_eq (y θ : ℝ) :
    (GB A κ).condCdfTheta (sg κ n) y θ =
      (∫ t in Iic θ, ff A κ t * qG ((y - t) / sg κ n)) / ∫ t, ff A κ t * qG ((y - t) / sg κ n) := by
  have hC := ff_int_pos hκ0 hκ1 hA (A := A)
  set C := ∫ y, ff A κ y
  have e : ∀ t, (GB A κ).postWeight (sg κ n) y t = ff A κ t * qG ((y - t) / sg κ n) / C :=
    fun t => by
      show pp A κ t * qG ((y - t) / sg κ n) = _
      unfold pp; ring
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity
  simp_rw [e]
  rw [integral_div, integral_div, integral_div]
  field_simp

include hκ0 hκ1 hA hκA in
/-- The sign quantity `(1+c) N - c Z` decomposes into the flat part, the bump, and a small
error. -/
lemma sign_decomp {y θ c : ℝ} (hfix : Qc qG ((y - θ) / sg κ n) = θ)
    (hy : |y - zz n| ≤ tt n / 8) (hc : (1 + c) * zz n = 1) (hc2 : 0 ≤ c) (hc3 : c ≤ 3)
    (hκE : κ * 10 ^ 7 ≤ 1) :
    ∃ err : ℝ, |err| ≤ sg κ n ^ 2 / 2 ∧
      (1 + c) * (∫ t in Iic θ, ff A κ t * qG ((y - t) / sg κ n)) -
        c * ∫ t, ff A κ t * qG ((y - t) / sg κ n) =
      sg κ n * (1 + c) * (zz n - θ) +
        (1 + c) * (∫ t in Iic θ, bump A κ n t * qG ((y - t) / sg κ n)) -
        c * (∫ t, bump A κ n t * qG ((y - t) / sg κ n)) + err := by
  have hς := sg_pos hκ0 n
  have hT := tt_pos n
  have hT1 := tt_le n
  set E := 110592 * sg κ n ^ 2 / tt n ^ 2 * (sg κ n * Real.pi) with hE
  have hN := decomp hκ0 hκ1 hA hκA n y (Iic θ) measurableSet_Iic
  have hZ := decomp hκ0 hκ1 hA hκA n y univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, setIntegral_univ, setIntegral_univ] at hZ
  have eN := rr_err hκ0 hκ1 hA hκA n hy (Iic θ) measurableSet_Iic
  have eZ := rr_err hκ0 hκ1 hA hκA n hy univ MeasurableSet.univ
  rw [setIntegral_univ] at eZ
  rw [ker_Iic hς, hfix] at hN
  rw [ker_total hς] at hZ
  set Nr := ∫ t in Iic θ, rr A κ n t * qG ((y - t) / sg κ n)
  set Zr := ∫ t, rr A κ n t * qG ((y - t) / sg κ n)
  refine ⟨(1 + c) * Nr - c * Zr, ?_, ?_⟩
  · -- `7E ≤ ς²/2`
    have hE' : E = 110592 * Real.pi * (κ * tt n) * sg κ n ^ 2 := by
      rw [hE, sg_eq]; field_simp
    have hpi := Real.pi_lt_four
    have hkt : κ * tt n ≤ κ / 16 := by nlinarith
    have h7 : 7 * E ≤ sg κ n ^ 2 / 2 := by
      rw [hE']
      have hpk : Real.pi * (κ * tt n) ≤ 4 * (κ / 16) :=
        mul_le_mul hpi.le hkt (by positivity) (by norm_num)
      have : 7 * (110592 * Real.pi * (κ * tt n)) ≤ 1 / 2 := by nlinarith
      nlinarith [sq_nonneg (sg κ n)]
    have eN' : |Nr| ≤ E := by rw [hE]; exact eN
    have eZ' : |Zr| ≤ E := by rw [hE]; exact eZ
    have h1 : |(1 + c) * Nr| ≤ 4 * E := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have := abs_nonneg Nr
      nlinarith
    have h2 : |c * Zr| ≤ 3 * E := by
      rw [abs_mul, abs_of_nonneg hc2]
      have := abs_nonneg Zr
      nlinarith
    calc |(1 + c) * Nr - c * Zr| ≤ |(1 + c) * Nr| + |c * Zr| := abs_sub _ _
      _ ≤ 7 * E := by linarith
      _ ≤ sg κ n ^ 2 / 2 := h7
  · rw [hN, hZ]
    have : sg κ n * (1 - θ) * (1 + c) - c * sg κ n = sg κ n * (1 + c) * (zz n - θ) := by
      have : (1 + c) * zz n = 1 := hc
      linear_combination (-(sg κ n)) * this
    linear_combination this

end

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology P5

noncomputable section

section
variable {A κ U : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hκA : κ * A ≤ 1)
  (hκE : κ * 10 ^ 7 ≤ 1) (hU : 0 < U) (hQ1 : Qc qG (-U) < 1 / 5) (hQ2 : 1 / 2 < Qc qG U)
  (hAq : 16 ≤ A * qG (U + 3)) (hκL : κ * (A + U + 4) ≤ 1) (n : ℕ)

include hU hQ1 hQ2 in
lemma exists_u {θ0 : ℝ} (h1 : 1 / 5 ≤ θ0) (h2 : θ0 ≤ 1 / 2) :
    ∃ u ∈ Icc (-U) U, Qc qG u = θ0 := by
  have hc : ContinuousOn (Qc qG) (Icc (-U) U) := (Qc_cont qG_int).continuousOn
  exact intermediate_value_Icc (by linarith) hc ⟨by linarith, by linarith⟩

lemma u_lt {u1 u2 : ℝ} (h : Qc qG u1 < Qc qG u2) : u1 < u2 :=
  (Qc_strictMono qG_int qG_pos).lt_iff_lt.1 h

include hκ0 in
lemma thr_eq {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x)
    {u θ0 : ℝ} (hu : Qc qG u = θ0) : θh (θ0 + sg κ n * u) = θ0 := by
  have hς := sg_pos hκ0 n
  have hatt : ∀ θ, (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff (θ0 + sg κ n * u)).1 θ =
      Qc qG ((θ0 + sg κ n * u - θ) / sg κ n) := fun θ => attack_cutoff (GB A κ) hς _ θ
  have e0 : (θ0 + sg κ n * u - θ0) / sg κ n = u := by field_simp; ring
  apply le_antisymm
  · by_contra h
    push Not at h
    have h1 := (hθh (θ0 + sg κ n * u) (θh (θ0 + sg κ n * u))).2 le_rfl
    rw [hatt] at h1
    have h2 : (θ0 + sg κ n * u - θh (θ0 + sg κ n * u)) / sg κ n < u := by
      rw [div_lt_iff₀ hς]; nlinarith
    have h3 := (Qc_strictMono qG_int qG_pos) h2
    rw [hu] at h3
    linarith
  · refine (hθh _ θ0).1 ?_
    rw [hatt, e0, hu]

include hκ0 hκ1 hA in
lemma Z_pos (y : ℝ) : 0 < ∫ t, ff A κ t * qG ((y - t) / sg κ n) := by
  have hς := sg_pos hκ0 n
  have hI : Integrable (fun t => ff A κ t * qG ((y - t) / sg κ n)) :=
    (ker_int hς y).bdd_mul (c := 1 + 2 * (κ * A)) (ff_diff hκ0 hκ1 hA).continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_pos (ff_pos hκ0 hA t)]; exact ff_le hκ0 hκ1 hA t)
  rw [integral_pos_iff_support_of_nonneg (fun t => (mul_pos (ff_pos hκ0 hA t) (qG_pos _)).le) hI]
  have : Function.support (fun t => ff A κ t * qG ((y - t) / sg κ n)) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (ff_pos hκ0 hA t) (qG_pos _)).ne'
  rw [this]; simp

include hκ0 hκ1 hA in
lemma phi_sign (y θ c : ℝ) :
    (1 + c) * (GB A κ).condCdfTheta (sg κ n) y θ - c =
      ((1 + c) * (∫ t in Iic θ, ff A κ t * qG ((y - t) / sg κ n)) -
        c * ∫ t, ff A κ t * qG ((y - t) / sg κ n)) / ∫ t, ff A κ t * qG ((y - t) / sg κ n) := by
  rw [cdf_eq hκ0 hκ1 hA n]
  have := Z_pos hκ0 hκ1 hA n y
  field_simp

include hκ0 hκ1 hA hκA hκE hU hκL in
/-- The value of `Φ` at the signal whose threshold is `θ0`. -/
lemma val_at {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x)
    {θ0 u c : ℝ} (hu : u ∈ Icc (-U) U) (hQ : Qc qG u = θ0)
    (hθ : |θ0 - zz n| ≤ (A + 2) * sg κ n) (hcz : (1 + c) * zz n = 1) (hc2 : 0 ≤ c) (hc3 : c ≤ 3) :
    ∃ err : ℝ, |err| ≤ sg κ n ^ 2 / 2 ∧
      (1 + c) * (GB A κ).condCdfTheta (sg κ n) (θ0 + sg κ n * u) (θh (θ0 + sg κ n * u)) - c =
      (sg κ n * (1 + c) * (zz n - θ0) +
        (1 + c) * (∫ t in Iic θ0, bump A κ n t * qG ((θ0 + sg κ n * u - t) / sg κ n)) -
        c * (∫ t, bump A κ n t * qG ((θ0 + sg κ n * u - t) / sg κ n)) + err) /
        ∫ t, ff A κ t * qG ((θ0 + sg κ n * u - t) / sg κ n) := by
  have hς := sg_pos hκ0 n
  have hT := tt_pos n
  have hT1 := tt_le n
  rw [thr_eq hκ0 n hθh hQ]
  have hfix : Qc qG ((θ0 + sg κ n * u - θ0) / sg κ n) = θ0 := by
    rw [show (θ0 + sg κ n * u - θ0) / sg κ n = u by field_simp; ring, hQ]
  have hy : |θ0 + sg κ n * u - zz n| ≤ tt n / 8 := by
    have hu' : |u| ≤ U := abs_le.2 ⟨hu.1, hu.2⟩
    have h1 : |θ0 + sg κ n * u - zz n| ≤ |θ0 - zz n| + sg κ n * |u| := by
      calc |θ0 + sg κ n * u - zz n| = |(θ0 - zz n) + sg κ n * u| := by ring_nf
        _ ≤ |θ0 - zz n| + |sg κ n * u| := abs_add_le _ _
        _ = |θ0 - zz n| + sg κ n * |u| := by rw [abs_mul, abs_of_pos hς]
    have h2 : sg κ n * |u| ≤ sg κ n * U := mul_le_mul_of_nonneg_left hu' hς.le
    have h3 : sg κ n * (A + U + 4) ≤ tt n / 256 := by
      rw [sg_eq]
      have e1 : κ * tt n ^ 3 * (A + U + 4) = (κ * (A + U + 4)) * tt n ^ 3 := by ring
      rw [e1]
      have h4 : (κ * (A + U + 4)) * tt n ^ 3 ≤ 1 * tt n ^ 3 :=
        mul_le_mul_of_nonneg_right hκL (by positivity)
      have h5 : tt n ^ 2 ≤ 1 / 256 := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨err, herr, heq⟩ := sign_decomp hκ0 hκ1 hA hκA n hfix hy hcz hc2 hc3 hκE
  refine ⟨err, herr, ?_⟩
  rw [phi_sign hκ0 hκ1 hA n, heq]

lemma c_facts (n : ℕ) : (1 + (1 / zz n - 1)) * zz n = 1 ∧ 2 ≤ 1 / zz n - 1 ∧ 1 / zz n - 1 < 3 := by
  have hT := tt_pos n
  have hT1 := tt_le n
  have hz : zz n = 1 / 4 + tt n := rfl
  have hz0 : 0 < zz n := by rw [hz]; linarith
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ hz0]; rw [hz]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hz0]; rw [hz]; linarith

include hκ0 hκL in
lemma sg_small : 4 * sg κ n + sg κ n * A + sg κ n * U ≤ 1 / 4096 := by
  have hT := tt_pos n
  have hT1 := tt_le n
  have h1 : sg κ n * (A + U + 4) ≤ 1 / 4096 := by
    rw [sg_eq]
    have e1 : κ * tt n ^ 3 * (A + U + 4) = (κ * (A + U + 4)) * tt n ^ 3 := by ring
    rw [e1]
    have h4 : (κ * (A + U + 4)) * tt n ^ 3 ≤ 1 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right hκL (by positivity)
    have h5 : tt n ^ 3 ≤ 1 / 4096 := by
      have : tt n ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ hT.le hT1 3
      linarith [show ((1 : ℝ) / 16) ^ 3 = 1 / 4096 by norm_num]
    linarith
  have : sg κ n * (A + U + 4) = 4 * sg κ n + sg κ n * A + sg κ n * U := by ring
  linarith

lemma y_close {ς a u U : ℝ} (hς : 0 < ς) (hu : u ∈ Icc (-U) U) (z : ℝ) :
    |z + a * ς + ς * u - z| ≤ (|a| + U) * ς := by
  have hu' : |u| ≤ U := abs_le.2 ⟨hu.1, hu.2⟩
  have e : z + a * ς + ς * u - z = a * ς + ς * u := by ring
  rw [e]
  calc |a * ς + ς * u| ≤ |a * ς| + |ς * u| := abs_add_le _ _
    _ = |a| * ς + ς * |u| := by rw [abs_mul, abs_mul, abs_of_pos hς]
    _ ≤ (|a| + U) * ς := by nlinarith

include hκ0 hκ1 hA hκA hκE hU hκL in
lemma low_pos {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x)
    {u : ℝ} (hu : u ∈ Icc (-U) U) (hQ : Qc qG u = zz n + (-(A + 2)) * sg κ n) :
    0 < (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n)
      (zz n + (-(A + 2)) * sg κ n + sg κ n * u)
      (θh (zz n + (-(A + 2)) * sg κ n + sg κ n * u)) - (1 / zz n - 1) := by
  have hς := sg_pos hκ0 n
  obtain ⟨hcz, hc2, hc3⟩ := c_facts n
  have hθ : |zz n + (-(A + 2)) * sg κ n - zz n| ≤ (A + 2) * sg κ n := by
    rw [show zz n + (-(A + 2)) * sg κ n - zz n = -((A + 2) * sg κ n) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  obtain ⟨err, herr, heq⟩ := val_at hκ0 hκ1 hA hκA hκE hU hκL n hθh hu hQ hθ hcz
    (by linarith) hc3.le
  rw [heq]
  apply div_pos _ (Z_pos hκ0 hκ1 hA n _)
  rw [bump_Iic_low hκ0 n (by nlinarith)]
  have hZb := bump_ker_upper hκ0 hA n (zz n + (-(A + 2)) * sg κ n + sg κ n * u)
  have he := (abs_le.1 herr).1
  have key : sg κ n * (1 + (1 / zz n - 1)) * (zz n - (zz n + (-(A + 2)) * sg κ n)) =
      sg κ n ^ 2 * ((1 + (1 / zz n - 1)) * (A + 2)) := by ring
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ 1 / zz n - 1 by linarith)
  have hs2 : 0 < sg κ n ^ 2 := by positivity
  nlinarith

include hκ0 hκ1 hA hκA hκE hU hAq hκL in
lemma mid_neg {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x)
    {u : ℝ} (hu : u ∈ Icc (-U) U) (hQ : Qc qG u = zz n + (-2) * sg κ n) :
    (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n)
      (zz n + (-2) * sg κ n + sg κ n * u)
      (θh (zz n + (-2) * sg κ n + sg κ n * u)) - (1 / zz n - 1) < 0 := by
  have hς := sg_pos hκ0 n
  obtain ⟨hcz, hc2, hc3⟩ := c_facts n
  have hs := sg_small hκ0 hκL (A := A) (U := U) n
  have hθ : |zz n + (-2) * sg κ n - zz n| ≤ (A + 2) * sg κ n := by
    rw [show zz n + (-2) * sg κ n - zz n = -(2 * sg κ n) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨err, herr, heq⟩ := val_at hκ0 hκ1 hA hκA hκE hU hκL n hθh hu hQ hθ hcz
    (by linarith) hc3.le
  rw [heq]
  apply div_neg_of_neg_of_pos _ (Z_pos hκ0 hκ1 hA n _)
  rw [bump_Iic_low hκ0 n (by nlinarith)]
  have hy : |zz n + (-2) * sg κ n + sg κ n * u - zz n| ≤ (U + 3 - 1 / 2) * sg κ n := by
    have := y_close (a := -2) hς hu (zz n)
    rw [show |(-2 : ℝ)| = 2 by norm_num] at this
    nlinarith
  have hZb := bump_ker_lower hκ0 hA n hy
  have he := (abs_le.1 herr).2
  have hs2 : 0 < sg κ n ^ 2 := by positivity
  have key : sg κ n * (1 + (1 / zz n - 1)) * (zz n - (zz n + (-2) * sg κ n)) =
      sg κ n ^ 2 * (2 * (1 + (1 / zz n - 1))) := by ring
  rw [key]
  have h9 : sg κ n ^ 2 * 9 ≤ sg κ n ^ 2 * (A * (9 / 16) * qG (U + 3)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hs2.le
  have h1 := mul_le_mul_of_nonneg_left (h9.trans hZb) (show 0 ≤ 1 / zz n - 1 by linarith)
  nlinarith

include hκ0 hκ1 hA hκA hκE hU hAq hκL in
lemma high_pos {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x)
    {u : ℝ} (hu : u ∈ Icc (-U) U) (hQ : Qc qG u = zz n + 2 * sg κ n) :
    0 < (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n)
      (zz n + 2 * sg κ n + sg κ n * u)
      (θh (zz n + 2 * sg κ n + sg κ n * u)) - (1 / zz n - 1) := by
  have hς := sg_pos hκ0 n
  obtain ⟨hcz, hc2, hc3⟩ := c_facts n
  have hθ : |zz n + 2 * sg κ n - zz n| ≤ (A + 2) * sg κ n := by
    rw [show zz n + 2 * sg κ n - zz n = 2 * sg κ n by ring, abs_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨err, herr, heq⟩ := val_at hκ0 hκ1 hA hκA hκE hU hκL n hθh hu hQ hθ hcz
    (by linarith) hc3.le
  rw [heq]
  apply div_pos _ (Z_pos hκ0 hκ1 hA n _)
  rw [bump_Iic_high hκ0 n (by nlinarith)]
  have hy : |zz n + 2 * sg κ n + sg κ n * u - zz n| ≤ (U + 3 - 1 / 2) * sg κ n := by
    have := y_close (a := 2) hς hu (zz n)
    rw [show |(2 : ℝ)| = 2 by norm_num] at this
    nlinarith
  have hZb := bump_ker_lower hκ0 hA n hy
  have he := (abs_le.1 herr).1
  have hs2 : 0 < sg κ n ^ 2 := by positivity
  have key : sg κ n * (1 + (1 / zz n - 1)) * (zz n - (zz n + 2 * sg κ n)) =
      -(sg κ n ^ 2 * (2 * (1 + (1 / zz n - 1)))) := by ring
  rw [key]
  have h9 : sg κ n ^ 2 * 9 ≤ sg κ n ^ 2 * (A * (9 / 16) * qG (U + 3)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hs2.le
  nlinarith

include hκ0 hκ1 hA hκA hκE hU hQ1 hQ2 hAq hκL in
/-- **Three sign changes.** At noise `ς = σ_n` and cost `c = 1/z_n - 1`, the function
`Φ(y) = (1+c) F_θ(θ̂(y) | y) - c` is positive, negative, positive at three increasing signals. -/
theorem three_points {θh : ℝ → ℝ}
    (hθh : ∀ x θ, θ ≤ (GB A κ).attackMass (sg κ n) (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x) :
    ∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      0 < (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n) y1 (θh y1) - (1 / zz n - 1) ∧
      (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n) y2 (θh y2) - (1 / zz n - 1) < 0 ∧
      0 < (1 + (1 / zz n - 1)) * (GB A κ).condCdfTheta (sg κ n) y3 (θh y3) - (1 / zz n - 1) := by
  have hς := sg_pos hκ0 n
  have hT := tt_pos n
  have hT1 := tt_le n
  have hz : zz n = 1 / 4 + tt n := rfl
  have hs := sg_small hκ0 hκL (A := A) (U := U) n
  have hςU : 0 ≤ sg κ n * U := by positivity
  have hApos : 0 < A := by
    by_contra h; push Not at h
    have := qG_pos (U + 3); nlinarith
  have hςA : 0 < sg κ n * A := mul_pos hς hApos
  have e1 : (-(A + 2)) * sg κ n = -(sg κ n * A) - 2 * sg κ n := by ring
  obtain ⟨u1, hu1, hQu1⟩ := exists_u hU hQ1 hQ2 (θ0 := zz n + (-(A + 2)) * sg κ n)
    (by linarith) (by linarith)
  obtain ⟨u2, hu2, hQu2⟩ := exists_u hU hQ1 hQ2 (θ0 := zz n + (-2) * sg κ n)
    (by linarith) (by linarith)
  obtain ⟨u3, hu3, hQu3⟩ := exists_u hU hQ1 hQ2 (θ0 := zz n + 2 * sg κ n)
    (by linarith) (by linarith)
  have h12 : u1 < u2 := u_lt (by rw [hQu1, hQu2]; linarith)
  have h23 : u2 < u3 := u_lt (by rw [hQu2, hQu3]; linarith)
  refine ⟨zz n + (-(A + 2)) * sg κ n + sg κ n * u1, zz n + (-2) * sg κ n + sg κ n * u2,
    zz n + 2 * sg κ n + sg κ n * u3, ?_, ?_,
    low_pos hκ0 hκ1 hA hκA hκE hU hκL n hθh hu1 hQu1,
    mid_neg hκ0 hκ1 hA hκA hκE hU hAq hκL n hθh hu2 hQu2,
    high_pos hκ0 hκ1 hA hκA hκE hU hAq hκL n hθh hu3 hQu3⟩
  · have : sg κ n * u1 < sg κ n * u2 := mul_lt_mul_of_pos_left h12 hς
    linarith
  · have : sg κ n * u2 < sg κ n * u3 := mul_lt_mul_of_pos_left h23 hς
    linarith

end

end

end ReputationExit.PB



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology P5

noncomputable section

theorem gainMixed_pure'' (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- A zero of `Φ` is a Nash cutoff. -/
lemma nash_of_zero (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (c : C) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (hc : 0 ≤ (c : ℝ)) {x0 : ℝ} (h0 : G.gain ς c (RegimeGame.cutoff x0).1 x0 = 0) :
    RegimeGame.cutoff x0 ∈ G.nash ς (PMF.pure c) := by
  have hA3' := hA3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfosd, -⟩ := hA3'
  have hg := fun x => (ReputationExit.gain_cost_difference G hς hA3 x0 x θh hθh).1 c
  intro x
  rw [gainMixed_pure'' G ς c]
  rcases lt_or_ge x x0 with hx | hx
  · have hv : (RegimeGame.cutoff x0).1 x = 1 := by
      simp [RegimeGame.cutoff, Set.indicator, hx]
    refine ⟨fun _ => hv, fun hneg => ?_⟩
    exfalso
    have hmono := hfosd (θh x0) hx.le
    simp only at hmono
    rw [hg x] at hneg
    rw [hg x0] at h0
    have h1c : 0 ≤ 1 + (c : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmono h1c]
  · have hv : (RegimeGame.cutoff x0).1 x = 0 := by
      simp [RegimeGame.cutoff, Set.indicator, not_lt.2 hx]
    refine ⟨fun hpos => ?_, fun _ => hv⟩
    exfalso
    have hmono := hfosd (θh x0) hx
    simp only at hmono
    rw [hg x] at hpos
    rw [hg x0] at h0
    have h1c : 0 ≤ 1 + (c : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmono h1c]

/-- **Disproof of `proposition_5_v2`.** -/
theorem disproof : ¬ (∀ (G : RegimeGame) (clo chi : ℝ), 0 < clo → clo ≤ chi →
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c) := by
  intro H
  obtain ⟨U, hU, hQ1, hQ2⟩ := exists_U
  have hq3 := qG_pos (U + 3)
  set A : ℝ := 16 / qG (U + 3) with hAdef
  have hA0 : 0 < A := by positivity
  have hAq : 16 ≤ A * qG (U + 3) := by rw [hAdef, div_mul_cancel₀ _ hq3.ne']
  set κ : ℝ := 1 / (10 ^ 7 * (A + U + 4)) with hκdef
  have hD : 0 < A + U + 4 := by linarith
  have hκ0 : 0 < κ := by positivity
  have hκL : κ * (A + U + 4) ≤ 1 := by
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  have hκ1 : κ ≤ 1 := by nlinarith
  have hκA : κ * A ≤ 1 := by nlinarith
  have hκE : κ * 10 ^ 7 ≤ 1 := by
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  obtain ⟨ςt, hςt, H'⟩ := H (GB A κ) 2 3 (by norm_num) (by norm_num)
  -- choose a bump scale below `ςt`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, sg κ n < ςt := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ςt / κ by positivity)
      (show (1 / 64 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    unfold sg
    have h1 : (1 / 64 : ℝ) ^ (N + 2) ≤ (1 / 64) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 64 : ℝ) ^ (N + 2) < ςt / κ := lt_of_le_of_lt h1 hN
    rw [lt_div_iff₀ hκ0] at h2
    linarith
  have hς := sg_pos hκ0 n
  obtain ⟨hpd, hpp, hpb, hpi, hp1, hps⟩ := pp_props hκ0 hκ1 hA0.le (A := A)
  have hA3 : (GB A κ).Assumption3 (sg κ n) :=
    (ReputationExit.assumption_3_gaussian_noise 1 one_pos (fun x => x) (pp A κ) (1 / 2)
      (sg κ n) hς).2 ⟨hpd, hpp, hpb, hpi, hp1, hps, by norm_num, by norm_num⟩
  obtain ⟨xstar, θstar, hU1, -, -⟩ := H' (sg κ n) ⟨hς, hn⟩ hA3
  obtain ⟨hcz, hc2, hc3⟩ := c_facts n
  set c : ℝ := 1 / zz n - 1 with hcdef
  have hcmem : c ∈ Set.Icc (2 : ℝ) 3 := ⟨hc2, hc3.le⟩
  have huniq := (hU1 c hcmem).2
  obtain ⟨θh, hθmono, hθh⟩ := P5.cutoff_threshold (GB A κ) hς qG_pos qG_int qG_one
  obtain ⟨y1, y2, y3, h12, h23, s1, s2, s3⟩ :=
    three_points hκ0 hκ1 hA0.le hκA hκE hU hQ1 hQ2 hAq hκL n hθh
  have hgain := fun y => (ReputationExit.gain_cost_difference (GB A κ) hς hA3 y y θh hθh).1 c
  have hcont := (ReputationExit.cutoff_gain_continuous (GB A κ) hς hA3 θh hθh).2.2.2 c
  set g := fun x => (GB A κ).gain (sg κ n) c (RegimeGame.cutoff x).1 x with hgdef
  have g1 : 0 < g y1 := by simp only [hgdef]; rw [hgain]; exact s1
  have g2 : g y2 < 0 := by simp only [hgdef]; rw [hgain]; exact s2
  have g3 : 0 < g y3 := by simp only [hgdef]; rw [hgain]; exact s3
  obtain ⟨x1, hx1, hgx1⟩ : ∃ x1 ∈ Set.Icc y1 y2, g x1 = 0 :=
    intermediate_value_Icc' h12.le hcont.continuousOn ⟨g2.le, g1.le⟩
  obtain ⟨x2, hx2, hgx2⟩ : ∃ x2 ∈ Set.Icc y2 y3, g x2 = 0 :=
    intermediate_value_Icc h23.le hcont.continuousOn ⟨g2.le, g3.le⟩
  have hx12 : x1 < x2 := by
    rcases eq_or_lt_of_le hx1.2 with h | h
    · rw [h] at hgx1; linarith
    · exact lt_of_lt_of_le h hx2.1
  let c' : Set.Icc (2 : ℝ) 3 := ⟨c, hcmem⟩
  have hn1 := nash_of_zero (GB A κ) hς hA3 c' θh hθh (by show (0 : ℝ) ≤ c; linarith) hgx1
  have hn2 := nash_of_zero (GB A κ) hς hA3 c' θh hθh (by show (0 : ℝ) ≤ c; linarith) hgx2
  have e1 := (ReputationExit.nash_survival_eq_cutoff (GB A κ) hς hA3 c' (xstar c) huniq _ hn1).1
  have e2 := (ReputationExit.nash_survival_eq_cutoff (GB A κ) hς hA3 c' (xstar c) huniq _ hn2).1
  have h0 := (e1 0).trans (e2 0).symm
  rw [attack_cutoff (GB A κ) hς, attack_cutoff (GB A κ) hς] at h0
  have hlt : (x1 - 0) / sg κ n < (x2 - 0) / sg κ n := by
    rw [div_lt_div_iff_of_pos_right hς]; linarith
  have := (Qc_strictMono qG_int qG_pos) hlt
  exact absurd h0 this.ne

end

end ReputationExit.PB


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution : ¬ (∀ (G : RegimeGame) (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi),
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c) :=
  ReputationExit.PB.disproof
