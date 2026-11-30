-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_engine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:58.653669+00:00
-- url     : https://prove2.me/submissions/5da56801-8f99-4811-b520-a385ae915048

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open FluidGreedyMatching.CliqueBomb

namespace FLHelp_engine

noncomputable section

variable {α : Type} [Fintype α] (step : α → PMF α) (x₀ : α) {k : ℕ}
  (c : α → Fin k → ℝ) (z : ℕ → Fin k → ℝ) (R : ℝ)

def Phi (t : ℕ) (x : α) : ℝ := ∑ j, (c x j - z t j) ^ 2

theorem Phi_nonneg (t : ℕ) (x : α) : 0 ≤ Phi c z t x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def nu : ℕ → α → ℝ
  | 0 => fun x => ((PMF.pure x₀) x).toReal
  | t + 1 => fun y => ∑ x, nu t x * (if Phi c z t x ≤ R then (step x y).toReal else 0)

def ex : ℕ → ℝ
  | 0 => 0
  | t + 1 => ex t + ∑ x, nu step x₀ c z R t x * (if Phi c z t x ≤ R then 0 else 1)

theorem nu_nonneg : ∀ t x, 0 ≤ nu step x₀ c z R t x := by
  intro t
  induction t with
  | zero => intro x; exact ENNReal.toReal_nonneg
  | succ t ih =>
    intro y
    simp only [nu]
    refine Finset.sum_nonneg (fun x _ => mul_nonneg (ih x) ?_)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_refl _

theorem ex_nonneg : ∀ t, 0 ≤ ex step x₀ c z R t := by
  intro t
  induction t with
  | zero => simp [ex]
  | succ t ih =>
    simp only [ex]
    refine add_nonneg ih (Finset.sum_nonneg (fun x _ => mul_nonneg (nu_nonneg _ _ _ _ _ _ _) ?_))
    split_ifs <;> norm_num

theorem pmf_sum_toReal (μ : PMF α) : ∑ y, (μ y).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top μ y)]
  have := μ.tsum_coe; rw [tsum_fintype] at this; rw [this]; simp

/-- Key identity: one step of the tube weights. -/
theorem nu_succ_sum (t : ℕ) (g : α → ℝ) :
    ∑ y, nu step x₀ c z R (t + 1) y * g y =
      ∑ x, nu step x₀ c z R t x * (if Phi c z t x ≤ R then pexp (step x) g else 0) := by
  simp only [nu]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs
  · unfold pexp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  · simp

theorem mass : ∀ t, ∑ x, nu step x₀ c z R t x + ex step x₀ c z R t = 1 := by
  intro t
  induction t with
  | zero => simp only [nu, ex, add_zero]; exact pmf_sum_toReal _
  | succ t ih =>
    have h1 := nu_succ_sum step x₀ c z R t (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    simp only [ex]
    have : ∀ x, nu step x₀ c z R t x * (if Phi c z t x ≤ R then pexp (step x) (fun _ => (1:ℝ)) else 0)
        + nu step x₀ c z R t x * (if Phi c z t x ≤ R then 0 else 1) = nu step x₀ c z R t x := by
      intro x; rw [pexp_const]; split_ifs <;> ring
    have hsum := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) => this x)
    rw [Finset.sum_add_distrib] at hsum
    linarith

theorem nu_sum_le (t : ℕ) : ∑ x, nu step x₀ c z R t x ≤ 1 := by
  have := mass step x₀ c z R t
  have := ex_nonneg step x₀ c z R t
  linarith

theorem nu_good (Good : α → Prop) (hgood0 : Good x₀)
    (hgood : ∀ x y, Good x → step x y ≠ 0 → Good y) :
    ∀ t x, nu step x₀ c z R t x ≠ 0 → Good x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp only [nu] at hx
    by_cases h : x = x₀
    · rw [h]; exact hgood0
    · exfalso; apply hx; simp [PMF.pure_apply, h]
  | succ t ih =>
    intro y hy
    simp only [nu] at hy
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hnu : nu step x₀ c z R t x ≠ 0 := left_ne_zero_of_mul hx
    have h2 := right_ne_zero_of_mul hx
    split_ifs at h2 with hP
    · apply hgood x y (ih x hnu)
      intro h0; apply h2; simp [h0]
    · exact absurd rfl h2

theorem part_i : ∀ t (f : α → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    pexp (iterLaw step x₀ t) f ≤ ∑ x, nu step x₀ c z R t x * f x + ex step x₀ c z R t := by
  intro t
  induction t with
  | zero =>
    intro f _ _
    simp only [iterLaw, nu, ex, add_zero]
    exact le_refl _
  | succ t ih =>
    intro f hf0 hf1
    have hstep : iterLaw step x₀ (t + 1) = (iterLaw step x₀ t).bind step := rfl
    rw [hstep, pexp_bind]
    have hg0 : ∀ x, 0 ≤ pexp (step x) f := by
      intro x
      have := pexp_mono (step x) (fun _ => (0:ℝ)) f (fun y _ => hf0 y)
      rwa [pexp_const] at this
    have hg1 : ∀ x, pexp (step x) f ≤ 1 := by
      intro x
      have := pexp_mono (step x) f (fun _ => (1:ℝ)) (fun y _ => hf1 y)
      rwa [pexp_const] at this
    refine le_trans (ih _ hg0 hg1) ?_
    rw [nu_succ_sum]
    simp only [ex]
    have : ∀ x, nu step x₀ c z R t x * pexp (step x) f ≤
        nu step x₀ c z R t x * (if Phi c z t x ≤ R then pexp (step x) f else 0) +
        nu step x₀ c z R t x * (if Phi c z t x ≤ R then 0 else 1) := by
      intro x
      have hn := nu_nonneg step x₀ c z R t x
      split_ifs
      · simp
      · simp only [mul_zero, zero_add, mul_one]
        exact mul_le_of_le_one_right hn (hg1 x)
    have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => this x)
    rw [Finset.sum_add_distrib] at hs
    linarith

theorem pexp_sum {ι : Type} [Fintype ι] (μ : PMF α) (g : ι → α → ℝ) :
    pexp μ (fun y => ∑ i, g i y) = ∑ i, pexp μ (g i) := by
  unfold pexp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem two_sqrt_le (P : ℝ) (hP : 0 ≤ P) : 2 * Real.sqrt P ≤ 1 + P := by
  nlinarith [sq_nonneg (Real.sqrt P - 1), Real.sq_sqrt hP]

theorem one_step (x : α) (t : ℕ) (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : ∀ y, step x y ≠ 0 → ∀ i, |c y i - c x i - (z (t + 1) i - z t i)| ≤ β)
    (hd : ∀ i, |pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i)| ≤
        a * Real.sqrt (Phi c z t x) + b) :
    pexp (step x) (Phi c z (t + 1)) ≤
      (1 + 2 * k * a + k * b) * Phi c z t x + (k * b + k * β ^ 2) := by
  set P := Phi c z t x with hPdef
  have hP : 0 ≤ P := Phi_nonneg c z t x
  have expand : Phi c z (t + 1) = fun y => ∑ i, ((c x i - z t i) ^ 2 +
      2 * (c x i - z t i) * (c y i - c x i - (z (t + 1) i - z t i)) +
      (c y i - c x i - (z (t + 1) i - z t i)) ^ 2) := by
    funext y; unfold Phi; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [expand, pexp_sum]
  have hterm : ∀ i, pexp (step x) (fun y => (c x i - z t i) ^ 2 +
      2 * (c x i - z t i) * (c y i - c x i - (z (t + 1) i - z t i)) +
      (c y i - c x i - (z (t + 1) i - z t i)) ^ 2) ≤
      (c x i - z t i) ^ 2 + 2 * |c x i - z t i| * (a * Real.sqrt P + b) + β ^ 2 := by
    intro i
    rw [pexp_add, pexp_add, pexp_const, pexp_const_mul]
    have hD : pexp (step x) (fun y => c y i - c x i - (z (t + 1) i - z t i)) =
        pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i) := by
      have := pexp_add (step x) (fun y => c y i) (fun _ => -(c x i) - (z (t + 1) i - z t i))
      rw [pexp_const] at this
      rw [show (fun y => c y i - c x i - (z (t + 1) i - z t i)) =
        (fun y => c y i + (-(c x i) - (z (t + 1) i - z t i))) from by funext y; ring, this]
      ring
    rw [hD]
    have hξ : pexp (step x) (fun y => (c y i - c x i - (z (t + 1) i - z t i)) ^ 2) ≤ β ^ 2 := by
      have := pexp_mono (step x) (fun y => (c y i - c x i - (z (t + 1) i - z t i)) ^ 2)
        (fun _ => β ^ 2) (fun y hy => by
          have h1 := hj y hy i
          have h2 := abs_nonneg (c y i - c x i - (z (t + 1) i - z t i))
          rw [← sq_abs]
          exact pow_le_pow_left₀ h2 h1 2)
      rwa [pexp_const] at this
    have hdi := hd i
    have hmul : 2 * (c x i - z t i) *
        (pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i)) ≤
        2 * |c x i - z t i| * (a * Real.sqrt P + b) := by
      have := abs_mul (c x i - z t i)
        (pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i))
      have h3 := le_abs_self ((c x i - z t i) *
        (pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i)))
      have h4 := mul_le_mul_of_nonneg_left hdi (abs_nonneg (c x i - z t i))
      nlinarith
    linarith
  refine le_trans (Finset.sum_le_sum (fun i _ => hterm i)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumsq : ∑ i, (c x i - z t i) ^ 2 = P := rfl
  have habs : ∀ i, |c x i - z t i| ≤ Real.sqrt P := by
    intro i
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => (c x j - z t j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsumabs : ∑ i, |c x i - z t i| ≤ k * Real.sqrt P := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => habs i)
    simpa using this
  have hA : 0 ≤ a * Real.sqrt P + b := by positivity
  have e1 : ∑ i, 2 * |c x i - z t i| * (a * Real.sqrt P + b) =
      2 * (a * Real.sqrt P + b) * ∑ i, |c x i - z t i| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ _i : Fin k, β ^ 2 = k * β ^ 2 := by simp
  rw [hsumsq, e1, e2]
  have hs : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP
  have h2s := two_sqrt_le P hP
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := mul_le_mul_of_nonneg_left hsumabs (by positivity : 0 ≤ 2 * (a * Real.sqrt P + b))
  have h5 : 2 * (a * Real.sqrt P + b) * (k * Real.sqrt P) =
      2 * k * a * P + k * b * (2 * Real.sqrt P) := by
    linear_combination (2 * (k:ℝ) * a) * hs
  have h6 : k * b * (2 * Real.sqrt P) ≤ k * b * (1 + P) :=
    mul_le_mul_of_nonneg_left h2s (by positivity)
  nlinarith

end

end FLHelp_engine

open FLHelp_engine in
theorem solution {α : Type} [Fintype α] (step : α → PMF α) (x₀ : α) {k : ℕ}
    (c : α → Fin k → ℝ) (z : ℕ → Fin k → ℝ) (Good : α → Prop)
    (hgood0 : Good x₀) (hgood : ∀ x y, Good x → step x y ≠ 0 → Good y)
    (a b β R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) (T : ℕ)
    (hjump : ∀ t < T, ∀ x y, Good x → step x y ≠ 0 →
      ∀ i, |c y i - c x i - (z (t + 1) i - z t i)| ≤ β)
    (hdrift : ∀ t < T, ∀ x, Good x → ∑ j, (c x j - z t j) ^ 2 ≤ R →
      ∀ i, |pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i)| ≤
        a * Real.sqrt (∑ j, (c x j - z t j) ^ 2) + b) :
    pexp (iterLaw step x₀ T) (fun x => if R < ∑ j, (c x j - z T j) ^ 2 then 1 else 0) ≤
      (1 + 2 * k * a + k * b) ^ T *
        (∑ j, (c x₀ j - z 0 j) ^ 2 + T * (k * b + k * β ^ 2)) / R := by
  classical
  set lam : ℝ := 1 + 2 * k * a + k * b with hlam
  set c' : ℝ := k * b + k * β ^ 2 with hc'
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlam1 : 1 ≤ lam := by
    have : 0 ≤ 2 * k * a + k * b := by positivity
    linarith
  have hc'0 : 0 ≤ c' := by positivity
  -- part (ii)
  have hii : ∀ t, t ≤ T → ∑ x, nu step x₀ c z R t x * Phi c z t x + R * ex step x₀ c z R t ≤
      lam ^ t * (Phi c z 0 x₀ + t * c') := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [nu, ex, mul_zero, add_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul]
      have := pexp_pure x₀ (Phi c z 0)
      unfold pexp at this
      rw [this]
    | succ t ih =>
      intro ht
      have htT : t < T := by omega
      have ih' := ih (by omega)
      rw [nu_succ_sum]
      simp only [ex]
      have hterm : ∀ x, nu step x₀ c z R t x *
          (if Phi c z t x ≤ R then pexp (step x) (Phi c z (t + 1)) else 0) +
          R * (nu step x₀ c z R t x * (if Phi c z t x ≤ R then 0 else 1)) ≤
          lam * (nu step x₀ c z R t x * Phi c z t x) + c' * nu step x₀ c z R t x := by
        intro x
        have hn := nu_nonneg step x₀ c z R t x
        have hPx := Phi_nonneg c z t x
        split_ifs with hP
        · simp only [mul_zero, add_zero]
          by_cases h0 : nu step x₀ c z R t x = 0
          · rw [h0]; simp
          · have hG := nu_good step x₀ c z R Good hgood0 hgood t x h0
            have hos := one_step step c z x t a b β ha hb
              (fun y hy i => hjump t htT x y hG hy i) (hdrift t htT x hG hP)
            have := mul_le_mul_of_nonneg_left hos hn
            nlinarith
        · simp only [mul_zero, zero_add, mul_one]
          push Not at hP
          have : R ≤ lam * Phi c z t x := by nlinarith
          nlinarith
      have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      simp only [← Finset.mul_sum] at hs
      have hnu1 := nu_sum_le step x₀ c z R t
      have hex := ex_nonneg step x₀ c z R t
      have hpow : 1 ≤ lam ^ (t + 1) := one_le_pow₀ hlam1
      have h1 : c' * ∑ x, nu step x₀ c z R t x ≤ c' := by nlinarith
      have h2 : R * ex step x₀ c z R t ≤ lam * (R * ex step x₀ c z R t) := by
        have : 0 ≤ R * ex step x₀ c z R t := mul_nonneg hR.le hex
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left ih' (by linarith : (0:ℝ) ≤ lam)
      have h4 : c' ≤ lam ^ (t + 1) * c' := by nlinarith
      have h5 : lam * (lam ^ t * (Phi c z 0 x₀ + t * c')) + lam ^ (t + 1) * c' =
          lam ^ (t + 1) * (Phi c z 0 x₀ + ((t + 1 : ℕ) : ℝ) * c') := by
        push_cast; ring
      nlinarith
  -- part (i) with the indicator
  have hi := part_i step x₀ c z R T (fun x => if R < Phi c z T x then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  have hind : ∑ x, nu step x₀ c z R T x * (if R < Phi c z T x then 1 else 0) ≤
      (∑ x, nu step x₀ c z R T x * Phi c z T x) / R := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hn := nu_nonneg step x₀ c z R T x
    have hPx := Phi_nonneg c z T x
    split_ifs with h
    · rw [mul_one, le_div_iff₀ hR]
      exact mul_le_mul_of_nonneg_left h.le hn
    · rw [mul_zero]; positivity
  have hfin := hii T le_rfl
  have hex : ex step x₀ c z R T = R * ex step x₀ c z R T / R := by field_simp
  have key : pexp (iterLaw step x₀ T) (fun x => if R < Phi c z T x then 1 else 0) ≤
      lam ^ T * (Phi c z 0 x₀ + T * c') / R := by
    refine le_trans hi ?_
    rw [hex]
    refine le_trans (add_le_add hind le_rfl) ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right hfin hR.le
  exact key
