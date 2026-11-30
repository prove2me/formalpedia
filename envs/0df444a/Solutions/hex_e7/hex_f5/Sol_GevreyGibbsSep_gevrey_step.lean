-- Prove2me | solution 1 for GevreyGibbsSep.gevrey_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:18:56.394134+00:00
-- url     : https://prove2.me/submissions/eed3a112-5022-4cdb-9539-4a01a59fc576

import Mathlib

open Complex Metric

namespace GevreyGibbsSep.Step

noncomputable def Fc (p : ℕ) (z : ℂ) : ℂ := Complex.exp (-(z ^ p)⁻¹ - ((1 - z) ^ p)⁻¹)

def Sset : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

theorem Sset_open : IsOpen Sset := by
  have : Sset = ({0}ᶜ : Set ℂ) ∩ {1}ᶜ := by ext z; simp [Sset]
  rw [this]; exact isOpen_compl_singleton.inter isOpen_compl_singleton

theorem Fc_diff (p : ℕ) : DifferentiableOn ℂ (Fc p) Sset := by
  intro z hz
  have h0 : z ^ p ≠ 0 := pow_ne_zero _ hz.1
  have h1 : (1 - z) ^ p ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hz.2))
  apply DifferentiableAt.differentiableWithinAt
  unfold Fc
  apply DifferentiableAt.cexp
  apply DifferentiableAt.sub
  · exact ((differentiableAt_id.pow p).inv h0).neg
  · exact (((differentiableAt_const _).sub differentiableAt_id).pow p).inv h1

theorem Fc_analytic (p : ℕ) : AnalyticOnNhd ℂ (Fc p) Sset :=
  (Fc_diff p).analyticOnNhd Sset_open

theorem iter_diff (p k : ℕ) (z : ℂ) (hz : z ∈ Sset) :
    DifferentiableAt ℂ (iteratedDeriv k (Fc p)) z := by
  rw [iteratedDeriv_eq_iterate]
  exact ((Fc_analytic p).iterated_deriv k z hz).differentiableAt

/-- `‖(1+u)^p - 1‖ ≤ (1+‖u‖)^p - 1`. -/
theorem norm_one_add_pow_sub_one (u : ℂ) (p : ℕ) :
    ‖(1 + u) ^ p - 1‖ ≤ (1 + ‖u‖) ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : (1 + u) ^ (p + 1) - 1 = (1 + u) * ((1 + u) ^ p - 1) + u := by ring
    rw [e]
    calc ‖(1 + u) * ((1 + u) ^ p - 1) + u‖ ≤ ‖1 + u‖ * ‖(1 + u) ^ p - 1‖ + ‖u‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (1 + ‖u‖) * ((1 + ‖u‖) ^ p - 1) + ‖u‖ := by
          gcongr
          · exact (norm_add_le _ _).trans (by simp)
      _ = (1 + ‖u‖) ^ (p + 1) - 1 := by ring

theorem exp_eighth : Real.exp (1 / 8) ≤ 8 / 7 := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
  linarith [show (1:ℝ) / (1 - 1/8) = 8/7 by norm_num]

/-- key: if `‖w - a‖ ≤ a/(8p)` with `a > 0`, then `Re (w^p)⁻¹ ≥ (a^p)⁻¹/2`. -/
theorem re_inv_pow_ge (p : ℕ) (hp : 1 ≤ p) (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw : ‖w - a‖ ≤ a / (8 * p)) : (1 / 2) * (a ^ p)⁻¹ ≤ ((w ^ p)⁻¹).re := by
  set u : ℂ := (w - a) / a with hu
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hwu : w = a * (1 + u) := by rw [hu]; field_simp; ring
  have hun : ‖u‖ ≤ 1 / (8 * p) := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ ha]
    calc ‖w - a‖ ≤ a / (8 * p) := hw
      _ = 1 / (8 * p) * a := by ring
  set v : ℂ := (1 + u) ^ p with hv
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hpow : (1 + ‖u‖) ^ p ≤ 8 / 7 := by
    calc (1 + ‖u‖) ^ p ≤ (Real.exp ‖u‖) ^ p := by
          gcongr; linarith [Real.add_one_le_exp ‖u‖]
      _ = Real.exp (p * ‖u‖) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 8) := by
          apply Real.exp_le_exp.2
          calc (p:ℝ) * ‖u‖ ≤ p * (1 / (8 * p)) := by gcongr
            _ = 1 / 8 := by field_simp
      _ ≤ 8 / 7 := exp_eighth
  have hv1 : ‖v - 1‖ ≤ 1 / 7 := by
    have := norm_one_add_pow_sub_one u p; rw [← hv] at this; linarith
  have hre : 6 / 7 ≤ v.re := by
    have h := Complex.abs_re_le_norm (v - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    have := abs_le.1 (h.trans hv1); linarith
  have hnv : ‖v‖ ≤ 8 / 7 := by
    calc ‖v‖ = ‖(v - 1) + 1‖ := by ring_nf
      _ ≤ ‖v - 1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 8 / 7 := by simp; linarith
  have hvne : v ≠ 0 := by intro h; rw [h] at hre; simp at hre; linarith
  have hnsq : Complex.normSq v ≤ 64 / 49 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg v
    nlinarith
  have hnsqpos : 0 < Complex.normSq v := Complex.normSq_pos.2 hvne
  have hinv : 1 / 2 ≤ (v⁻¹).re := by
    rw [Complex.inv_re, le_div_iff₀ hnsqpos]; nlinarith
  have hwp : w ^ p = ((a ^ p : ℝ) : ℂ) * v := by rw [hwu, mul_pow, hv]; push_cast; ring
  rw [hwp, mul_inv, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have : 0 < (a ^ p)⁻¹ := by positivity
  nlinarith


theorem cauchy_bound (p : ℕ) (hp : 1 ≤ p) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    ‖iteratedDeriv k (Fc p) (x : ℂ)‖ ≤
      k.factorial * Real.exp (-(1 / 2) * ((min x (1 - x)) ^ p)⁻¹) / ((min x (1 - x)) / (8 * p)) ^ k := by
  set μ := min x (1 - x) with hμ
  have hμpos : 0 < μ := lt_min hx0 (by linarith)
  have hμx : μ ≤ x := min_le_left _ _
  have hμ1 : μ ≤ 1 - x := min_le_right _ _
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  set r := μ / (8 * p) with hr
  have hrpos : 0 < r := by positivity
  have hr8 : r ≤ μ / 8 := by
    rw [hr]; apply div_le_div_of_nonneg_left hμpos.le (by norm_num); linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hrpos
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hrpos.ne']
    refine (Fc_diff p).mono ?_
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    constructor
    · rintro rfl
      simp at hz
      rw [abs_of_pos hx0] at hz; linarith
    · rintro rfl
      have : ‖(1:ℂ) - x‖ = 1 - x := by
        rw [show (1:ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [this] at hz; linarith
  · intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    unfold Fc
    rw [Complex.norm_exp, Complex.sub_re, Complex.neg_re]
    apply Real.exp_le_exp.2
    have h1 := re_inv_pow_ge p hp x hx0 z (by
      rw [hz]; calc r = μ / (8 * p) := hr
        _ ≤ x / (8 * p) := by gcongr)
    have h2 := re_inv_pow_ge p hp (1 - x) (by linarith) (1 - z) (by
      rw [show (1:ℂ) - z - ((1 - x : ℝ) : ℂ) = -(z - x) by push_cast; ring, norm_neg, hz]
      calc r = μ / (8 * p) := hr
        _ ≤ (1 - x) / (8 * p) := by gcongr)
    have hA : 0 ≤ (x ^ p)⁻¹ := by positivity
    have hB : 0 ≤ ((1 - x) ^ p)⁻¹ := by have : 0 < 1 - x := by linarith
                                        positivity
    have hmin : (μ ^ p)⁻¹ ≤ (x ^ p)⁻¹ + ((1 - x) ^ p)⁻¹ := by
      rcases min_choice x (1 - x) with h | h
      · rw [← hμ] at h; rw [h]; linarith
      · rw [← hμ] at h; rw [h]; linarith
    nlinarith


noncomputable def gfun (p : ℕ) (x : ℝ) : ℝ := expNegInvGlue (x ^ p)
noncomputable def psi (p : ℕ) (x : ℝ) : ℝ := gfun p x * gfun p (1 - x)

theorem psi_contDiff (p : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi p) := by
  unfold psi gfun
  exact (expNegInvGlue.contDiff.comp (contDiff_id.pow p)).mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_id).pow p))

theorem psi_eq (p : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    psi p x = (Fc p (x : ℂ)).re := by
  have h1 : 0 < x ^ p := pow_pos hx0 p
  have h2 : 0 < (1 - x) ^ p := pow_pos (by linarith) p
  have : Fc p (x : ℂ) = ((Real.exp (-(x ^ p)⁻¹ - ((1 - x) ^ p)⁻¹) : ℝ) : ℂ) := by
    unfold Fc; push_cast; ring_nf
  rw [this, Complex.ofReal_re]
  unfold psi gfun expNegInvGlue
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2), ← Real.exp_add]; ring_nf

theorem psi_iter (p : ℕ) (k : ℕ) : ∀ x : ℝ, 0 < x → x < 1 →
    iteratedDeriv k (psi p) x = (iteratedDeriv k (Fc p) (x : ℂ)).re := by
  induction k with
  | zero => intro x h0 h1; simpa using psi_eq p x h0 h1
  | succ k ih =>
    intro x h0 h1
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (psi p) =ᶠ[nhds x]
        fun y : ℝ => (iteratedDeriv k (Fc p) (y : ℂ)).re := by
      filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨h0, h1⟩)] with y hy
      exact ih y hy.1 hy.2
    rw [hev.deriv_eq]
    have hS : (x : ℂ) ∈ Sset := by
      constructor
      · exact_mod_cast h0.ne'
      · intro h; have : x = 1 := by exact_mod_cast h
        linarith
    have hd := (iter_diff p k x hS).hasDerivAt.real_of_complex
    rw [hd.deriv, iteratedDeriv_succ]

/-- `(a!)^p ≤ (p a)!` -/
theorem fact_pow_le (p : ℕ) (hp : 1 ≤ p) (a : ℕ) : (a.factorial) ^ p ≤ (p * a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ, mul_pow, show p * (a + 1) = p * a + p by ring,
      ← Nat.factorial_mul_ascFactorial]
    rw [mul_comm ((a + 1) ^ p)]
    apply Nat.mul_le_mul ih
    calc (a + 1) ^ p ≤ (p * a + 1) ^ p := by
          apply Nat.pow_le_pow_left; nlinarith
      _ ≤ (p * a + 1).ascFactorial p := Nat.pow_succ_le_ascFactorial _ _

theorem jfact_pow (p k j : ℕ) (hp : 1 ≤ p) (hj : p * j < k + p) :
    (j.factorial) ^ p ≤ 2 ^ (k + p) * k.factorial := by
  rcases j with _ | a
  · simp; exact Nat.le_trans (Nat.one_le_two_pow) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
  · rw [Nat.factorial_succ, mul_pow]
    have h1 : p * a ≤ k := by nlinarith
    apply Nat.mul_le_mul
    · calc (a + 1) ^ p ≤ (2 ^ (a + 1)) ^ p := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ (p * (a + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (k + p) := Nat.pow_le_pow_right (by norm_num) hj.le
    · exact (fact_pow_le p hp a).trans (Nat.factorial_le h1)

theorem jfact_real (p k j : ℕ) (hp : 1 ≤ p) (hj : p * j < k + p) :
    (j.factorial : ℝ) ≤ 2 ^ (k + 1) * (k.factorial : ℝ) ^ ((p : ℝ)⁻¹) := by
  have hpne : p ≠ 0 := by omega
  have h := jfact_pow p k j hp hj
  have hR : ((j.factorial : ℝ)) ^ p ≤ (2 ^ (k + 1)) ^ p * (k.factorial : ℝ) := by
    have : ((j.factorial ^ p : ℕ) : ℝ) ≤ ((2 ^ (k + p) * k.factorial : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    refine this.trans ?_
    gcongr
    rw [← pow_mul]; apply pow_le_pow_right₀ (by norm_num); nlinarith
  calc (j.factorial : ℝ) = (((j.factorial : ℝ)) ^ p) ^ ((p : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hpne).symm
    _ ≤ ((2 ^ (k + 1)) ^ p * (k.factorial : ℝ)) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)
    _ = 2 ^ (k + 1) * (k.factorial : ℝ) ^ ((p : ℝ)⁻¹) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.pow_rpow_inv_natCast (by positivity) hpne]

theorem poly_exp_bound (p k j : ℕ) (u : ℝ) (hu : 1 ≤ u) (hkj : k ≤ p * j) :
    u ^ k * Real.exp (-(1 / 2) * u ^ p) ≤ 2 ^ j * j.factorial := by
  have hup : 0 ≤ u ^ p / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hup j
  have h2 : u ^ k ≤ (u ^ p) ^ j := by rw [← pow_mul]; exact pow_le_pow_right₀ hu hkj
  have hjf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ hjf, div_pow] at h1
  have he : 0 < Real.exp (-(1 / 2) * u ^ p) := Real.exp_pos _
  have hee : Real.exp (u ^ p / 2) * Real.exp (-(1 / 2) * u ^ p) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h3 : (u ^ p) ^ j ≤ 2 ^ j * j.factorial * Real.exp (u ^ p / 2) := by
    have h2j : (0:ℝ) < 2 ^ j := by positivity
    rw [div_le_iff₀ h2j] at h1; nlinarith
  calc u ^ k * Real.exp (-(1 / 2) * u ^ p) ≤ (2 ^ j * j.factorial * Real.exp (u ^ p / 2)) *
        Real.exp (-(1 / 2) * u ^ p) := by gcongr; exact h2.trans h3
    _ = 2 ^ j * j.factorial := by rw [mul_assoc, hee, mul_one]


noncomputable def Bd (p k : ℕ) : ℝ :=
  2 * (32 * p) ^ k * k.factorial * (k.factorial : ℝ) ^ ((p : ℝ)⁻¹)

theorem psi_bound_open (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    |iteratedDeriv k (psi p) x| ≤ Bd p k := by
  rw [psi_iter p k x hx0 hx1]
  refine (Complex.abs_re_le_norm _).trans ((cauchy_bound p hp x hx0 hx1 k).trans ?_)
  set μ := min x (1 - x) with hμ
  have hμpos : 0 < μ := lt_min hx0 (by linarith)
  have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hx1.le
  set u := μ⁻¹ with hu
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_inv₀ hμpos |>.2 hμ1
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  -- choose j
  set j := (k + p - 1) / p with hj
  have hdm := Nat.div_add_mod (k + p - 1) p
  have hmod := Nat.mod_lt (k + p - 1) (show p > 0 by omega)
  rw [← hj] at hdm
  have hkj : k ≤ p * j := by
    generalize p * j = P at hdm ⊢; generalize (k + p - 1) % p = r at hdm hmod; omega
  have hjk : p * j < k + p := by
    generalize p * j = P at hdm ⊢; generalize (k + p - 1) % p = r at hdm hmod; omega
  have hjle : j ≤ k := by
    by_contra h; push Not at h
    have : p * (k + 1) ≤ p * j := Nat.mul_le_mul_left p h
    nlinarith
  have hA := poly_exp_bound p k j u hu1 hkj
  have hB := jfact_real p k j hp hjk
  have h2j : (2:ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hjle
  have hrew : (k.factorial : ℝ) * Real.exp (-(1 / 2) * (μ ^ p)⁻¹) / (μ / (8 * p)) ^ k
      = k.factorial * (8 * p) ^ k * (u ^ k * Real.exp (-(1 / 2) * u ^ p)) := by
    have he : (μ ^ p)⁻¹ = u ^ p := by rw [hu, inv_pow]
    rw [he, div_pow, hu, inv_pow]; field_simp
    rw [← mul_pow, mul_one_div_cancel hμpos.ne', one_pow]
  rw [hrew]
  have hkf : (0:ℝ) ≤ k.factorial := by positivity
  have hkf' : (0:ℝ) ≤ (k.factorial : ℝ) ^ ((p : ℝ)⁻¹) := by positivity
  calc (k.factorial : ℝ) * (8 * p) ^ k * (u ^ k * Real.exp (-(1 / 2) * u ^ p))
      ≤ k.factorial * (8 * p) ^ k * (2 ^ k * (2 ^ (k + 1) * (k.factorial : ℝ) ^ ((p : ℝ)⁻¹))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hA.trans ?_
        exact mul_le_mul h2j hB (by positivity) (by positivity)
    _ = Bd p k := by
        unfold Bd
        have : (32 * (p:ℝ)) ^ k = 2 ^ k * 2 ^ k * 8 ^ k * (p:ℝ) ^ k := by
          rw [mul_pow, show (32:ℝ) = 2 * 2 * 8 by norm_num, mul_pow, mul_pow]
        rw [this, pow_succ, mul_pow]; ring

theorem psi_zero_neg (p : ℕ) (hp : Odd p) (y : ℝ) (hy : y ≤ 0) : psi p y = 0 := by
  unfold psi gfun
  rw [expNegInvGlue.zero_of_nonpos (Odd.pow_nonpos hp hy), zero_mul]

theorem psi_zero_gt (p : ℕ) (hp : Odd p) (y : ℝ) (hy : 1 ≤ y) : psi p y = 0 := by
  unfold psi gfun
  rw [expNegInvGlue.zero_of_nonpos (x := (1 - y) ^ p) (Odd.pow_nonpos hp (by linarith)), mul_zero]

theorem psi_pos (p : ℕ) (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : 0 < psi p y := by
  unfold psi gfun
  exact mul_pos (expNegInvGlue.pos_of_pos (pow_pos h0 p))
    (expNegInvGlue.pos_of_pos (pow_pos (by linarith) p))

theorem psi_nonneg (p : ℕ) (y : ℝ) : 0 ≤ psi p y := by
  unfold psi gfun; exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem psi_bound (p : ℕ) (hp : 1 ≤ p) (hodd : Odd p) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (psi p) x| ≤ Bd p k := by
  have hBd : 0 ≤ Bd p k := by unfold Bd; positivity
  have hcont : Continuous (iteratedDeriv k (psi p)) :=
    (psi_contDiff p).continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hclosed : IsClosed {x | |iteratedDeriv k (psi p) x| ≤ Bd p k} :=
    isClosed_le hcont.abs continuous_const
  have hneg : ∀ x : ℝ, x < 0 → |iteratedDeriv k (psi p) x| ≤ Bd p k := by
    intro x hx
    have hev : psi p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using psi_zero_neg p hodd y (le_of_lt hy)
    rw [(hev.iteratedDeriv k).eq_of_nhds]
    simpa [iteratedDeriv_const] using hBd
  have hgt : ∀ x : ℝ, 1 < x → |iteratedDeriv k (psi p) x| ≤ Bd p k := by
    intro x hx
    have hev : psi p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using psi_zero_gt p hodd y (le_of_lt hy)
    rw [(hev.iteratedDeriv k).eq_of_nhds]
    simpa [iteratedDeriv_const] using hBd
  rcases lt_trichotomy x 0 with h | h | h
  · exact hneg x h
  · have : x ∈ closure (Set.Iio (0:ℝ)) := by rw [closure_Iio]; exact h.le
    exact (closure_minimal (fun y hy => hneg y hy) hclosed) this
  · rcases lt_trichotomy x 1 with h' | h' | h'
    · exact psi_bound_open p hp k x h h'
    · have : x ∈ closure (Set.Ioi (1:ℝ)) := by rw [closure_Ioi]; exact h'.ge
      exact (closure_minimal (fun y hy => hgt y hy) hclosed) this
    · exact hgt x h'


noncomputable def Zc (p : ℕ) : ℝ := ∫ y in (0:ℝ)..1, psi p y
noncomputable def theta (p : ℕ) (x : ℝ) : ℝ := (Zc p)⁻¹ * ∫ y in (0:ℝ)..x, psi p y

theorem psi_cont (p : ℕ) : Continuous (psi p) :=
  (psi_contDiff p).continuous

theorem Zc_pos (p : ℕ) : 0 < Zc p :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((psi_cont p).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (fun y hy => psi_pos p y hy.1 hy.2) zero_lt_one

theorem theta_hasDeriv (p : ℕ) (x : ℝ) : HasDerivAt (theta p) ((Zc p)⁻¹ * psi p x) x :=
  ((psi_cont p).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem theta_deriv (p : ℕ) : deriv (theta p) = fun x => (Zc p)⁻¹ * psi p x :=
  funext fun x => (theta_hasDeriv p x).deriv

theorem theta_contDiff (p : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (theta p) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (theta_hasDeriv p x).differentiableAt, ?_⟩
  rw [theta_deriv]; exact contDiff_const.mul (psi_contDiff p)

theorem theta_iter (p k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (theta p) x = (Zc p)⁻¹ * iteratedDeriv k (psi p) x := by
  rw [iteratedDeriv_succ', theta_deriv, iteratedDeriv_const_mul_field]

theorem int_zero_neg (p : ℕ) (hp : Odd p) (x : ℝ) (hx : x ≤ 0) :
    ∫ y in (0:ℝ)..x, psi p y = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro y hy
    rw [Set.uIcc_of_ge hx] at hy
    exact psi_zero_neg p hp y hy.2

theorem int_one_gt (p : ℕ) (hp : Odd p) (x : ℝ) (hx : 1 ≤ x) :
    ∫ y in (0:ℝ)..x, psi p y = Zc p := by
  rw [← intervalIntegral.integral_add_adjacent_intervals ((psi_cont p).intervalIntegrable 0 1)
    ((psi_cont p).intervalIntegrable 1 x)]
  rw [intervalIntegral.integral_congr (a := 1) (b := x) (g := fun _ => (0:ℝ))]
  · simp [Zc]
  · intro y hy
    rw [Set.uIcc_of_le hx] at hy
    exact psi_zero_gt p hp y hy.1

theorem int_bounds (p : ℕ) (hp : Odd p) (x : ℝ) :
    0 ≤ ∫ y in (0:ℝ)..x, psi p y ∧ ∫ y in (0:ℝ)..x, psi p y ≤ Zc p := by
  rcases le_or_gt x 0 with h | h
  · rw [int_zero_neg p hp x h]; exact ⟨le_rfl, (Zc_pos p).le⟩
  rcases le_or_gt 1 x with h' | h'
  · rw [int_one_gt p hp x h']; exact ⟨(Zc_pos p).le, le_rfl⟩
  have h0 : 0 ≤ ∫ y in (0:ℝ)..x, psi p y :=
    intervalIntegral.integral_nonneg h.le (fun y _ => psi_nonneg p y)
  have h1 : 0 ≤ ∫ y in x..1, psi p y :=
    intervalIntegral.integral_nonneg h'.le (fun y _ => psi_nonneg p y)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((psi_cont p).intervalIntegrable (μ := MeasureTheory.volume) 0 x)
    ((psi_cont p).intervalIntegrable (μ := MeasureTheory.volume) x 1)
  refine ⟨h0, ?_⟩
  unfold Zc; rw [← hadd]; linarith

end GevreyGibbsSep.Step

open GevreyGibbsSep.Step in
theorem solution : ∀ m : ℕ, 1 ≤ m → ∃ θ : ℝ → ℝ, ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ ∧ (∀ x : ℝ, x ≤ 0 → θ x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → θ x = 1) ∧ (∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := by
  intro m hm
  set p := 2 * m + 1 with hpdef
  have hp1 : 1 ≤ p := by omega
  have hodd : Odd p := ⟨m, rfl⟩
  have hZ := Zc_pos p
  refine ⟨theta p, max 1 (2 / Zc p), 32 * p, le_max_left _ _, by positivity, theta_contDiff p,
    ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [theta, int_zero_neg p hodd x hx]
  · intro x hx; simp only [theta, int_one_gt p hodd x hx]; field_simp
  · intro x
    obtain ⟨h0, h1⟩ := int_bounds p hodd x
    refine ⟨by unfold theta; positivity, ?_⟩
    unfold theta
    rw [inv_mul_le_iff₀ hZ]; linarith
  · intro n hn x
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [theta_iter, abs_mul, abs_inv, abs_of_pos hZ]
    have hb := psi_bound p hp1 hodd k x
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hpR : (p:ℝ) = 2 * m + 1 := by rw [hpdef]; push_cast; ring
    have h32 : (1:ℝ) ≤ 32 * p := by rw [hpR]; linarith
    have hkf1 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    have hkf2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hexp : (p : ℝ)⁻¹ ≤ 1 / m := by
      rw [one_div]; apply inv_anti₀ (by positivity); rw [hpR]; linarith
    have hr1 : (k.factorial : ℝ) ^ ((p : ℝ)⁻¹) ≤ ((k + 1).factorial : ℝ) ^ ((1:ℝ) / m) :=
      (Real.rpow_le_rpow (by positivity) hkf2 (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (hkf1.trans hkf2) hexp)
    have hsplit : (((k + 1).factorial : ℕ) : ℝ) ^ (1 + (1:ℝ) / m)
        = (k + 1).factorial * ((k + 1).factorial : ℝ) ^ ((1:ℝ) / m) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hsplit]
    calc (Zc p)⁻¹ * |iteratedDeriv k (psi p) x| ≤ (Zc p)⁻¹ * Bd p k :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 / Zc p) * (32 * p) ^ k * (k.factorial * (k.factorial : ℝ) ^ ((p : ℝ)⁻¹)) := by
          unfold Bd; ring
      _ ≤ max 1 (2 / Zc p) * (32 * (p:ℝ)) ^ (k + 1) *
          ((k + 1).factorial * ((k + 1).factorial : ℝ) ^ ((1:ℝ) / m)) := by
          gcongr
          · exact le_max_right _ _
          · omega
