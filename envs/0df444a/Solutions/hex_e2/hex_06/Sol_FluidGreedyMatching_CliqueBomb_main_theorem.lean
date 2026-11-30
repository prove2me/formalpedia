-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.main_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:10.399858+00:00
-- url     : https://prove2.me/submissions/ae2983b9-68ad-458c-8274-81f294dad5a3

import Mathlib
import Definitions.hex_47.hex_5e.Def_FluidGreedyMatching_CliqueBomb_DoubleBomb
import Definitions.hex_5e.hex_ad.Def_FluidGreedyMatching_CliqueBomb_ExactConstant
section
set_option autoImplicit false
namespace FluidGreedyMatching.CliqueBomb
noncomputable section
def pexp {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x
def iterLaw {α : Type} (step : α → PMF α) (x : α) : ℕ → PMF α
  | 0 => PMF.pure x
  | t + 1 => (iterLaw step x t).bind step
theorem pexp_pure {α : Type} [Fintype α] [DecidableEq α] (x : α) (f : α → ℝ) :
    pexp (PMF.pure x) f = f x := by
  unfold pexp
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ x) h
theorem pexp_bind {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (k : α → PMF β)
    (f : β → ℝ) : pexp (μ.bind k) f = pexp μ (fun x => pexp (k x) f) := by
  unfold pexp
  simp only [PMF.bind_apply, tsum_fintype]
  have hfin : ∀ y x, μ x * (k x) y ≠ ⊤ := fun y x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun x _ => hfin _ x), ENNReal.toReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
theorem pexp_map {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (f : β → ℝ) : pexp (μ.map g) f = pexp μ (fun x => f (g x)) := by
  classical
  rw [← PMF.bind_pure_comp, pexp_bind]
  simp only [Function.comp, pexp_pure]
theorem pexp_add {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pexp μ (fun x => f x + g x) = pexp μ f + pexp μ g := by
  unfold pexp; rw [← Finset.sum_add_distrib]; congr 1; funext x; ring
theorem pexp_const_mul {α : Type} [Fintype α] (μ : PMF α) (a : ℝ) (f : α → ℝ) :
    pexp μ (fun x => a * f x) = a * pexp μ f := by
  unfold pexp; rw [Finset.mul_sum]; congr 1; funext x; ring
theorem pexp_const {α : Type} [Fintype α] (μ : PMF α) (a : ℝ) :
    pexp μ (fun _ => a) = a := by
  unfold pexp
  rw [← Finset.sum_mul]
  have h : ∑ x, (μ x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x)]
    have := μ.tsum_coe; rw [tsum_fintype] at this; rw [this]; simp
  rw [h, one_mul]
theorem pexp_mono {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ)
    (h : ∀ x, μ x ≠ 0 → f x ≤ g x) : pexp μ f ≤ pexp μ g := by
  unfold pexp
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx : μ x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
theorem iterLaw_add {α : Type} (step : α → PMF α) (x : α) (t s : ℕ) :
    iterLaw step x (t + s) = (iterLaw step x t).bind (fun y => iterLaw step y s) := by
  induction s with
  | zero => simp [iterLaw]
  | succ s ih =>
    rw [← add_assoc, iterLaw, ih, PMF.bind_bind]
    rfl
theorem runLaw_eq_iterLaw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rule : NeighborRule V) (t : ℕ) :
    runLaw G rule t = iterLaw (stepLaw G rule) (Finset.univ, ∅) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runLaw, iterLaw, ih]
theorem expectedSize_eq_pexp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    expectedSize G = pexp (runLaw G none (Fintype.card V)) (fun S => (S.2.card : ℝ)) := by
  unfold expectedSize outputLaw
  rw [← pexp_map (runLaw G none (Fintype.card V)) Prod.snd (fun M => (M.card : ℝ))]
  rfl
def BombInv {n m : ℕ} (S : RunState (BombVertex n m)) : Prop :=
  (∀ i : Fin n, (Sum.inl ((0 : Fin 4), i) : BombVertex n m) ∈ S.1 →
      (Sum.inl ((2 : Fin 4), i) : BombVertex n m) ∈ S.1) ∧
  (∀ i : Fin n, (Sum.inl ((1 : Fin 4), i) : BombVertex n m) ∈ S.1 →
      (Sum.inl ((3 : Fin 4), i) : BombVertex n m) ∈ S.1) ∧
  (∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) ∧
  2 * S.2.card + S.1.card ≤ 4 * n + 2 * m
def exactDrift (κ : Bool) (c : Vec 8) : Vec 8 :=
  let k : ℝ := if κ then 1 else 0
  let U := activeMass c
  let dX := 1 + k * (c 0 - 1) + c 1 + c 4 + c 5
  let dY := 1 + k * (c 1 - 1) + c 0 + c 4 + c 6
  ![(-2 * c 0 - k * c 0 * (c 0 - 1) / dX - c 0 * c 1 / dY - c 4 * c 0 / (c 0 + 1) - c 5) / U,
    (-2 * c 1 - k * c 1 * (c 1 - 1) / dY - c 0 * c 1 / dX - c 4 * c 1 / (c 1 + 1) - c 6) / U,
    (-(c 0 / dX) - c 2) / U,
    (-(c 1 / dY) - c 3) / U,
    (-(c 0 * c 4 / dX) - c 1 * c 4 / dY - 2 * c 4) / U,
    (c 1 * c 4 / dY + c 4 * c 1 / (c 1 + 1) - c 0 * c 5 / dX - c 5) / U,
    (c 0 * c 4 / dX + c 4 * c 0 / (c 0 + 1) - c 1 * c 6 / dY - c 6) / U,
    (2 * c 0 + 2 * c 1 + 2 * c 4 + c 5 + c 6) / U]
def limDrift (κ : Bool) (z : Vec 8) : Vec 8 :=
  let k : ℝ := if κ then 1 else 0
  let u := activeMass z
  let ηX := k * z 0 + z 1 + z 4 + z 5
  let ηY := k * z 1 + z 0 + z 4 + z 6
  ![(-2 * z 0 - k * z 0 ^ 2 / ηX - z 0 * z 1 / ηY - z 4 - z 5) / u,
    (-2 * z 1 - k * z 1 ^ 2 / ηY - z 0 * z 1 / ηX - z 4 - z 6) / u,
    -(z 2) / u,
    -(z 3) / u,
    -(z 4 * (2 + z 0 / ηX + z 1 / ηY)) / u,
    (z 4 * (1 + z 1 / ηY) - z 5 * (1 + z 0 / ηX)) / u,
    (z 4 * (1 + z 0 / ηX) - z 6 * (1 + z 1 / ηY)) / u,
    (2 * z 0 + 2 * z 1 + 2 * z 4 + z 5 + z 6) / u]
def inBox (e : ℝ) (z : Vec 8) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 3) ∧ e ≤ z 0 ∧ e ≤ z 1
def trajR (r : ℝ) : Vec 8 :=
  let h := hubAsRatio r
  let q := r * hubAsRatio r
  let w := (gamma r / (7 * r ^ 2)) ^ ((1 : ℝ) / 3)
  ![h, h, w, w, q ^ 2, q - q ^ 2, q - q ^ 2, ∫ x in (1 : ℝ)..r, exactIntegrand x]
end
end FluidGreedyMatching.CliqueBomb
end
section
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
theorem FluidGreedyMatching.CliqueBomb.fl_engine {α : Type} [Fintype α] (step : α → PMF α) (x₀ : α) {k : ℕ}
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
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
namespace FLHelp_stepsupp
theorem step_support {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S S' : RunState V) (h : stepLaw G none S S' ≠ 0) :
    (S.1 = ∅ ∧ S' = S) ∨ ∃ v ∈ S.1,
      ((∀ w ∈ S.1, ¬ G.Adj v w) ∧ S' = (S.1.erase v, S.2)) ∨
      ∃ w ∈ S.1, G.Adj v w ∧ S' = ((S.1.erase v).erase w, insert s(v, w) S.2) := by
  classical
  have hm : S' ∈ (stepLaw G none S).support := h
  unfold stepLaw at hm
  split_ifs at hm with hU
  · right
    rw [PMF.mem_support_bind_iff] at hm
    obtain ⟨v, hv, hv2⟩ := hm
    rw [PMF.mem_support_uniformOfFinset_iff] at hv
    refine ⟨v, hv, ?_⟩
    simp only at hv2
    split_ifs at hv2 with hN
    · right
      rw [PMF.support_map] at hv2
      obtain ⟨w, hw, rfl⟩ := hv2
      rw [PMF.mem_support_uniformOfFinset_iff] at hw
      unfold activeNeighbors at hw
      have hw' := hw
      rw [Finset.mem_filter] at hw'
      exact ⟨w, hw'.1, hw'.2, rfl⟩
    · left
      rw [PMF.mem_support_pure_iff] at hv2
      refine ⟨fun w hw hvw => hN ⟨w, ?_⟩, hv2⟩
      unfold activeNeighbors
      simp only [Finset.mem_filter]
      exact ⟨hw, hvw⟩
  · left
    rw [PMF.mem_support_pure_iff] at hm
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp hU, hm⟩
theorem card_filter_close {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (D : Finset ι) (hD : D.card ≤ 2) (h : ∀ i, i ∉ D → (P i ↔ Q i)) :
    |((Finset.univ.filter P).card : ℝ) - (Finset.univ.filter Q).card| ≤ 2 := by
  have h1 : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_union_left _ (by simpa using (h i hiD).1 (by simpa using hi))
  have h2 : Finset.univ.filter Q ⊆ Finset.univ.filter P ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_union_left _ (by simpa using (h i hiD).2 (by simpa using hi))
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  rw [abs_le]; constructor
  · have : ((Finset.univ.filter Q).card : ℝ) ≤ (Finset.univ.filter P).card + D.card := by
      exact_mod_cast c2
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    linarith
  · have : ((Finset.univ.filter P).card : ℝ) ≤ (Finset.univ.filter Q).card + D.card := by
      exact_mod_cast c1
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    linarith
variable {n m : ℕ}
theorem hub_close (U U' : Finset (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ U' ↔ x ∈ U)) (c : Fin 4) :
    |(hubClassCount U' c : ℝ) - hubClassCount U c| ≤ 2 := by
  classical
  unfold hubClassCount
  refine card_filter_close _ _ (Finset.univ.filter
    (fun i : Fin n => (Sum.inl (c, i) : BombVertex n m) = v ∨ Sum.inl (c, i) = w)) ?_ ?_
  · have : (Finset.univ.filter
        (fun i : Fin n => (Sum.inl (c, i) : BombVertex n m) = v ∨ Sum.inl (c, i) = w)).card
          ≤ ({v, w} : Finset (BombVertex n m)).card := by
      refine Finset.card_le_card_of_injOn (fun i => Sum.inl (c, i)) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact hi
      · intro i _ j _ hij; simpa using hij
    exact this.trans (Finset.card_le_two)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact H _ hi.1 hi.2
theorem pair_close (U U' : Finset (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ U' ↔ x ∈ U)) (p q : Bool) :
    |(pairCount U' p q : ℝ) - pairCount U p q| ≤ 2 := by
  classical
  unfold pairCount
  refine card_filter_close _ _ (Finset.univ.filter
    (fun j : Fin m => (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = v ∨
      (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = w ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) = v ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) = w)) ?_ ?_
  · refine (Finset.card_le_card_of_injOn (t := ({v, w} : Finset (BombVertex n m)))
      (fun j => if (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = v ∨
        (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = w then Sum.inr ((0 : Fin 2), j)
        else Sum.inr ((1 : Fin 2), j)) ?_ ?_).trans Finset.card_le_two
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      split_ifs with h
      · exact h
      · tauto
    · intro i _ j _ hij
      simp only at hij
      split_ifs at hij <;> simp_all
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    rw [H _ hj.1 hj.2.1, H _ hj.2.2.1 hj.2.2.2]
theorem counts_close (S S' : RunState (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ S'.1 ↔ x ∈ S.1))
    (hM : |(S'.2.card : ℝ) - S.2.card| ≤ 2) (i : Fin 8) :
    |bombCounts S' i - bombCounts S i| ≤ 2 := by
  fin_cases i
  · exact hub_close S.1 S'.1 v w H 0
  · exact hub_close S.1 S'.1 v w H 1
  · exact hub_close S.1 S'.1 v w H 2
  · exact hub_close S.1 S'.1 v w H 3
  · exact pair_close S.1 S'.1 v w H true true
  · exact pair_close S.1 S'.1 v w H true false
  · exact pair_close S.1 S'.1 v w H false true
  · exact hM
theorem antX (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) (w : BombVertex n (satellites σ n))
    (h : (doubleBomb σ κ n).Adj (Sum.inl ((2 : Fin 4), i)) w) : w = Sum.inl ((0 : Fin 4), i) := by
  obtain ⟨_, h⟩ := h
  rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · simp only [bombEdge] at h
    rcases h with h | h
    · rcases h with h | h | h | h <;> simp_all
    · rcases h with h | h | h | h
      · obtain ⟨rfl, -, rfl⟩ := h; rfl
      · exact absurd h.2.1 (by decide)
      · exact absurd h.2 (by decide)
      · obtain ⟨-, rfl, h⟩ := h; rcases h with h | h <;> exact absurd h (by decide)
  · simp [bombEdge] at h
theorem antY (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) (w : BombVertex n (satellites σ n))
    (h : (doubleBomb σ κ n).Adj (Sum.inl ((3 : Fin 4), i)) w) : w = Sum.inl ((1 : Fin 4), i) := by
  obtain ⟨_, h⟩ := h
  rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · simp only [bombEdge] at h
    rcases h with h | h
    · rcases h with h | h | h | h <;> simp_all
    · rcases h with h | h | h | h
      · exact absurd h.2.1 (by decide)
      · obtain ⟨rfl, -, rfl⟩ := h; rfl
      · exact absurd h.2 (by decide)
      · obtain ⟨-, rfl, h⟩ := h; rcases h with h | h <;> exact absurd h (by decide)
  · simp [bombEdge] at h
theorem hubant_adj (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) :
    (doubleBomb σ κ n).Adj (Sum.inl ((2 : Fin 4), i)) (Sum.inl ((0 : Fin 4), i)) :=
  ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
theorem hubantY_adj (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) :
    (doubleBomb σ κ n).Adj (Sum.inl ((3 : Fin 4), i)) (Sum.inl ((1 : Fin 4), i)) :=
  ⟨by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
end FLHelp_stepsupp
open FLHelp_stepsupp
theorem FluidGreedyMatching.CliqueBomb.fl_step_support (σ : ℝ) (κ : Bool) (n : ℕ) :
    BombInv ((Finset.univ, ∅) : RunState (BombVertex n (satellites σ n))) ∧
    ∀ S S' : RunState (BombVertex n (satellites σ n)), BombInv S →
      stepLaw (doubleBomb σ κ n) none S S' ≠ 0 →
      BombInv S' ∧ ∀ i, |bombCounts S' i - bombCounts S i| ≤ 2 := by
  classical
  refine ⟨⟨fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _,
    fun e he => absurd he (Finset.notMem_empty e), ?_⟩, ?_⟩
  · simp [Fintype.card_sum, Fintype.card_prod]
  intro S S' hS hstep
  obtain ⟨h1, h2, h3, h4⟩ := hS
  rcases step_support _ S S' hstep with ⟨_, rfl⟩ | ⟨v, hv, ⟨hno, rfl⟩ | ⟨w, hw, hadj, rfl⟩⟩
  · exact ⟨⟨h1, h2, h3, h4⟩, fun i => by simp⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, h1 i hi.2⟩
      rintro hvi
      exact hno _ hi.2 (hvi ▸ hubant_adj σ κ n i)
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, h2 i hi.2⟩
      rintro hvi
      exact hno _ hi.2 (hvi ▸ hubantY_adj σ κ n i)
    · intro e he x hx hx'
      exact h3 e he x hx (Finset.mem_of_mem_erase hx')
    · exact le_trans (by simpa using Finset.card_erase_le) h4
    · intro i
      refine counts_close S _ v v ?_ (by simp) i
      intro x hx _
      simp [Finset.mem_erase, hx]
  · have hvw : v ≠ w := hadj.ne
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, ?_, h1 i hi.2.2⟩
      · rintro hwi
        exact hi.2.1 (antX σ κ n i v (hwi ▸ hadj.symm)).symm
      · rintro hvi
        exact hi.1 (antX σ κ n i w (hvi ▸ hadj)).symm
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, ?_, h2 i hi.2.2⟩
      · rintro hwi
        exact hi.2.1 (antY σ κ n i v (hwi ▸ hadj.symm)).symm
      · rintro hvi
        exact hi.1 (antY σ κ n i w (hvi ▸ hadj)).symm
    · intro e he x hx hx'
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp_all
      · exact h3 e he x hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
    · have hw' : w ∈ S.1.erase v := Finset.mem_erase.2 ⟨hvw.symm, hw⟩
      have e1 := Finset.card_erase_add_one hv
      have e2 := Finset.card_erase_add_one hw'
      have e3 := Finset.card_insert_le s(v, w) S.2
      simp only
      omega
    · intro i
      refine counts_close S _ v w ?_ ?_ i
      · intro x hx hx'
        simp [Finset.mem_erase, hx, hx']
      · have e3 := Finset.card_insert_le s(v, w) S.2
        have e4 := Finset.card_le_card (Finset.subset_insert s(v, w) S.2)
        simp only
        rw [abs_le]; constructor
        · have : ((S.2.card : ℕ) : ℝ) ≤ (insert s(v, w) S.2).card := by exact_mod_cast e4
          linarith
        · have : (((insert s(v, w) S.2).card : ℕ) : ℝ) ≤ S.2.card + 1 := by exact_mod_cast e3
          linarith
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
set_option linter.unusedSimpArgs false
namespace FLHelp_drift
theorem pexp_uniform {α : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    pexp (PMF.uniformOfFinset s hs) f = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  classical
  unfold pexp
  simp only [PMF.uniformOfFinset_apply]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl (fun x hx => ?_)
    simp [hx, ENNReal.toReal_inv]
  · intro x _ hx
    simp [hx]
theorem pexp_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : RunState V) (hU : S.1.Nonempty) (f : RunState V → ℝ) :
    pexp (stepLaw G none S) f = (S.1.card : ℝ)⁻¹ * ∑ v ∈ S.1,
      (if (activeNeighbors G S.1 v).Nonempty then
        ((activeNeighbors G S.1 v).card : ℝ)⁻¹ *
          ∑ w ∈ activeNeighbors G S.1 v, f ((S.1.erase v).erase w, insert s(v, w) S.2)
      else f (S.1.erase v, S.2)) := by
  unfold stepLaw
  rw [dif_pos hU, pexp_bind, pexp_uniform]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  dsimp only
  split_ifs with hN
  · rw [pexp_map, pexp_uniform]
  · rw [pexp_pure]
variable {n m : ℕ}
theorem hub_eq (U : Finset (BombVertex n m)) (c : Fin 4) :
    (hubClassCount U c : ℝ) = ∑ i : Fin n, if (Sum.inl (c, i) : BombVertex n m) ∈ U then 1 else 0 := by
  unfold hubClassCount
  rw [Finset.card_filter]; push_cast; rfl
theorem pair_eq (U : Finset (BombVertex n m)) (p q : Bool) :
    (pairCount U p q : ℝ) = ∑ j : Fin m,
      if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U ↔ q = true)) then 1 else 0 := by
  unfold pairCount
  rw [Finset.card_filter]; push_cast; rfl
theorem sum_change {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (j0 : ι)
    (h : ∀ j, j ≠ j0 → g j = f j) : ∑ j, g j = ∑ j, f j - f j0 + g j0 := by
  rw [Fintype.sum_eq_add_sum_compl j0 g, Fintype.sum_eq_add_sum_compl j0 f]
  have : ∑ i ∈ ({j0}ᶜ : Finset ι), g i = ∑ i ∈ ({j0}ᶜ : Finset ι), f i :=
    Finset.sum_congr rfl (fun j hj => h j (by simpa using hj))
  rw [this]; ring
theorem hub_erase_inl (U : Finset (BombVertex n m)) (c d : Fin 4) (i : Fin n) :
    (hubClassCount (U.erase (Sum.inl (d, i))) c : ℝ) =
      hubClassCount U c - (if d = c ∧ (Sum.inl (d, i) : BombVertex n m) ∈ U then 1 else 0) := by
  rw [hub_eq, hub_eq U c,
    sum_change (fun j => if (Sum.inl (c, j) : BombVertex n m) ∈ U then (1:ℝ) else 0) _ i]
  · by_cases hdc : d = c
    · subst hdc; by_cases h : (Sum.inl (d, i) : BombVertex n m) ∈ U <;> simp [h]
    · have : (Sum.inl (c, i) : BombVertex n m) ≠ Sum.inl (d, i) := by
        intro h; apply hdc; simp at h; exact h.symm
      simp [hdc, Finset.mem_erase, this]
  · intro j hj
    have : (Sum.inl (c, j) : BombVertex n m) ≠ Sum.inl (d, i) := by
      intro h; apply hj; simp at h; exact h.2
    simp [Finset.mem_erase, this]
theorem hub_erase_inr (U : Finset (BombVertex n m)) (c : Fin 4) (x : Fin 2 × Fin m) :
    (hubClassCount (U.erase (Sum.inr x)) c : ℝ) = hubClassCount U c := by
  rw [hub_eq, hub_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.mem_erase]
theorem pair_erase_inl (U : Finset (BombVertex n m)) (p q : Bool) (x : Fin 4 × Fin n) :
    (pairCount (U.erase (Sum.inl x)) p q : ℝ) = pairCount U p q := by
  rw [pair_eq, pair_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.mem_erase]
theorem pair_erase_inr (U : Finset (BombVertex n m)) (p q : Bool) (d : Fin 2) (j : Fin m) :
    (pairCount (U.erase (Sum.inr (d, j))) p q : ℝ) = pairCount U p q
      - (if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U ↔ q = true)) then 1 else 0)
      + (if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U.erase (Sum.inr (d, j)) ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U.erase (Sum.inr (d, j)) ↔ q = true))
        then 1 else 0) := by
  rw [pair_eq, pair_eq, sum_change _ _ j]
  intro j' hj
  have h0 : (Sum.inr ((0 : Fin 2), j') : BombVertex n m) ≠ Sum.inr (d, j) := by
    intro h; apply hj; simp at h; exact h.2
  have h1 : (Sum.inr ((1 : Fin 2), j') : BombVertex n m) ≠ Sum.inr (d, j) := by
    intro h; apply hj; simp at h; exact h.2
  simp [Finset.mem_erase, h0, h1]
def ev (k : Fin 8) : Vec 8 := Pi.single k 1
def selfDel (U : Finset (BombVertex n m)) : BombVertex n m → Vec 8
  | Sum.inl (c, i) => if (Sum.inl (c, i) : BombVertex n m) ∈ U then ev ⟨c.val, by omega⟩ else 0
  | Sum.inr (d, j) => if (Sum.inr (d, j) : BombVertex n m) ∈ U then
      (if d = 0 then (if (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U then ev 4 - ev 6 else ev 5)
       else (if (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U then ev 4 - ev 5 else ev 6))
    else 0
theorem counts_erase (U : Finset (BombVertex n m)) (M : Finset (Sym2 (BombVertex n m)))
    (x : BombVertex n m) :
    bombCounts (U.erase x, M) = bombCounts (U, M) - selfDel U x := by
  funext k
  rcases x with ⟨c, i⟩ | ⟨d, j⟩
  · fin_cases c <;> fin_cases k <;>
      simp [bombCounts, selfDel, ev, hub_erase_inl, pair_erase_inl] <;>
      split_ifs <;> simp_all
  · fin_cases d <;> fin_cases k <;>
      simp [bombCounts, selfDel, ev, hub_erase_inr, pair_erase_inr,
        Finset.mem_erase] <;>
      by_cases h0 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
      by_cases h1 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h0, h1]
theorem sum_univ_bomb {E : Type} [AddCommMonoid E] (g : BombVertex n m → E) :
    ∑ v, g v = ∑ i, g (Sum.inl (0, i)) + ∑ i, g (Sum.inl (1, i)) + ∑ i, g (Sum.inl (2, i)) +
      ∑ i, g (Sum.inl (3, i)) + ∑ j, g (Sum.inr (0, j)) + ∑ j, g (Sum.inr (1, j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_two]
  simp only [add_assoc]
variable (σ : ℝ) (κ : Bool) (n)
theorem nbr_sum {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (v : BombVertex n (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U v, F w =
      ∑ w, (by classical exact if w ∈ U ∧ (doubleBomb σ κ n).Adj v w then F w else 0) := by
  classical
  unfold activeNeighbors
  rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ U)]
  · refine Finset.sum_congr rfl (fun w hw => ?_)
    simp [hw]
  · intro w _ hw; simp [hw]
theorem nbr_Xhub {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i)), F w =
      (∑ i', if (Sum.inl (0, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (0, i')) else 0) + (∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0) + (if Sum.inl (2, i) ∈ U then F (Sum.inl (2, i)) else 0) + (∑ j', if Sum.inr (0, j') ∈ U then F (Sum.inr (0, j')) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if (Sum.inl (0, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;>
      by_cases hk : κ = true <;> rcases eq_or_ne i' i with hi | hi
    all_goals first
      | (subst hi; simp [h, hk, doubleBomb, bombEdge])
      | simp [h, hk, hi, hi.symm, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = if Sum.inl (2, i) ∈ U then F (Sum.inl (2, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = ∑ j', if Sum.inr (0, j') ∈ U then F (Sum.inr (0, j')) else 0 := by
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    by_cases h : (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
theorem nbr_Yhub {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i)), F w =
      (∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0) + (∑ i', if (Sum.inl (1, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (1, i')) else 0) + (if Sum.inl (3, i) ∈ U then F (Sum.inl (3, i)) else 0) + (∑ j', if Sum.inr (1, j') ∈ U then F (Sum.inr (1, j')) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if (Sum.inl (1, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;>
      by_cases hk : κ = true <;> rcases eq_or_ne i' i with hi | hi
    all_goals first
      | (subst hi; simp [h, hk, doubleBomb, bombEdge])
      | simp [h, hk, hi, hi.symm, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = if Sum.inl (3, i) ∈ U then F (Sum.inl (3, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = ∑ j', if Sum.inr (1, j') ∈ U then F (Sum.inr (1, j')) else 0 := by
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    by_cases h : (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
theorem nbr_Xant {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), F w =
      (if Sum.inl (0, i) ∈ U then F (Sum.inl (0, i)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = if Sum.inl (0, i) ∈ U then F (Sum.inl (0, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
theorem nbr_Yant {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), F w =
      (if Sum.inl (1, i) ∈ U then F (Sum.inl (1, i)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = if Sum.inl (1, i) ∈ U then F (Sum.inl (1, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
theorem nbr_P {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (j : Fin (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), F w =
      (∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0) + (if Sum.inr (1, j) ∈ U then F (Sum.inr (1, j)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = if Sum.inr (1, j) ∈ U then F (Sum.inr (1, j)) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [doubleBomb, bombEdge]
    · intro j' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
theorem nbr_Q {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (j : Fin (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), F w =
      (∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0) + (if Sum.inr (0, j) ∈ U then F (Sum.inr (0, j)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = if Sum.inr (0, j) ∈ U then F (Sum.inr (0, j)) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [doubleBomb, bombEdge]
    · intro j' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]
section Lcount
variable {n} {E : Type} [AddCommGroup E] [Module ℝ E]
theorem L1 (U : Finset (BombVertex n m)) (c : Fin 4) (A : E) :
    (∑ i, if (Sum.inl (c, i) : BombVertex n m) ∈ U then A else 0) = (hubClassCount U c : ℝ) • A := by
  rw [hub_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp
theorem L1k (U : Finset (BombVertex n m)) (c : Fin 4) (i : Fin n)
    (hc : (Sum.inl (c, i) : BombVertex n m) ∈ U) (A : E) :
    (∑ i', if ((Sum.inl (c, i') : BombVertex n m) ∈ U ∧ κ = true ∧ i' ≠ i) then A else 0) =
      ((if κ then 1 else 0) * ((hubClassCount U c : ℝ) - 1)) • A := by
  cases κ
  · simp
  · simp only [if_true, one_mul, true_and]
    rw [sub_smul, one_smul, ← L1 U c A]
    have := Fintype.sum_eq_add_sum_compl i
      (fun i' => if (Sum.inl (c, i') : BombVertex n m) ∈ U then A else 0)
    have h2 := Fintype.sum_eq_add_sum_compl i
      (fun i' => if ((Sum.inl (c, i') : BombVertex n m) ∈ U ∧ i' ≠ i) then A else 0)
    rw [this, h2]
    simp only [hc, if_true, ne_eq, not_true_eq_false, and_false, if_false, zero_add]
    have h3 : ∑ x ∈ ({i}ᶜ : Finset (Fin n)),
        (if ((Sum.inl (c, x) : BombVertex n m) ∈ U ∧ ¬x = i) then A else 0) =
        ∑ x ∈ ({i}ᶜ : Finset (Fin n)), (if (Sum.inl (c, x) : BombVertex n m) ∈ U then A else 0) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have : ¬ x = i := by simpa using hx
      simp [this]
    rw [h3]; abel
theorem L2 (U : Finset (BombVertex n m)) (ch ca : Fin 4)
    (hinv : ∀ i, (Sum.inl (ch, i) : BombVertex n m) ∈ U → (Sum.inl (ca, i) : BombVertex n m) ∈ U)
    (A B : E) :
    (∑ i, if (Sum.inl (ca, i) : BombVertex n m) ∈ U then
        (if (Sum.inl (ch, i) : BombVertex n m) ∈ U then A else B) else 0) =
      (hubClassCount U ch : ℝ) • A + ((hubClassCount U ca : ℝ) - hubClassCount U ch) • B := by
  rw [hub_eq, hub_eq, Finset.sum_smul, sub_smul, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h1 : (Sum.inl (ch, i) : BombVertex n m) ∈ U
  · simp [h1, hinv i h1]
  · by_cases h2 : (Sum.inl (ca, i) : BombVertex n m) ∈ U <;> simp [h1, h2]
theorem L3 (U : Finset (BombVertex n m)) (A B : E) :
    (∑ j, if (Sum.inr (0, j) : BombVertex n m) ∈ U then
        (if (Sum.inr (1, j) : BombVertex n m) ∈ U then A else B) else 0) =
      (pairCount U true true : ℝ) • A + (pairCount U true false : ℝ) • B := by
  rw [pair_eq, pair_eq, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
    by_cases h2 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h1, h2]
theorem L3' (U : Finset (BombVertex n m)) (A B : E) :
    (∑ j, if (Sum.inr (1, j) : BombVertex n m) ∈ U then
        (if (Sum.inr (0, j) : BombVertex n m) ∈ U then A else B) else 0) =
      (pairCount U true true : ℝ) • A + (pairCount U false true : ℝ) • B := by
  rw [pair_eq, pair_eq, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
    by_cases h2 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h1, h2]
theorem counts_insert (U : Finset (BombVertex n m)) (M : Finset (Sym2 (BombVertex n m)))
    (e : Sym2 (BombVertex n m)) (he : e ∉ M) :
    bombCounts (U, insert e M) = bombCounts (U, M) + ev 7 := by
  funext k
  fin_cases k <;> simp [bombCounts, ev, Finset.card_insert_of_notMem he]
end Lcount
noncomputable def afterVec (S : RunState (BombVertex n (satellites σ n))) (v : BombVertex n (satellites σ n)) :
    Vec 8 :=
  if (activeNeighbors (doubleBomb σ κ n) S.1 v).Nonempty then
    ((activeNeighbors (doubleBomb σ κ n) S.1 v).card : ℝ)⁻¹ •
      ∑ w ∈ activeNeighbors (doubleBomb σ κ n) S.1 v,
        bombCounts ((S.1.erase v).erase w, insert s(v, w) S.2)
  else bombCounts (S.1.erase v, S.2)
theorem pexp_counts (S : RunState (BombVertex n (satellites σ n))) (hU : S.1.Nonempty)
    (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none S) (fun S' => bombCounts S' i) =
      ((S.1.card : ℝ)⁻¹ • ∑ v ∈ S.1, afterVec n σ κ S v) i := by
  rw [pexp_step _ _ hU]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  unfold afterVec
  split_ifs <;> simp [Finset.sum_apply]
theorem after_nonempty (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n))))
    (hM : ∀ e ∈ M, ∀ x ∈ e, x ∉ U) (v : BombVertex n (satellites σ n)) (hv : v ∈ U)
    (hN : (activeNeighbors (doubleBomb σ κ n) U v).Nonempty) :
    afterVec n σ κ (U, M) v = bombCounts (U, M) - selfDel U v + ev 7 -
      ((activeNeighbors (doubleBomb σ κ n) U v).card : ℝ)⁻¹ •
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U v, selfDel (U.erase v) w := by
  unfold afterVec
  rw [if_pos hN]
  dsimp only
  have hc : ((activeNeighbors (doubleBomb σ κ n) U v).card : ℝ) ≠ 0 := by
    have := hN.card_pos; positivity
  have : ∀ w ∈ activeNeighbors (doubleBomb σ κ n) U v,
      bombCounts ((U.erase v).erase w, insert s(v, w) M) =
        (bombCounts (U, M) - selfDel U v + ev 7) - selfDel (U.erase v) w := by
    intro w _
    have he : s(v, w) ∉ M := fun h => hM _ h v (Sym2.mem_mk_left v w) hv
    rw [counts_insert _ _ _ he, counts_erase, counts_erase]; abel
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem after_empty (S : RunState (BombVertex n (satellites σ n))) (v : BombVertex n (satellites σ n))
    (hN : ¬ (activeNeighbors (doubleBomb σ κ n) S.1 v).Nonempty) :
    afterVec n σ κ S v = bombCounts (S.1.erase v, S.2) := by
  unfold afterVec; rw [if_neg hN]
section Lsat
variable {n} {E : Type} [AddCommGroup E] [Module ℝ E]
theorem L3s (U : Finset (BombVertex n m)) (A : E) :
    (∑ j, if (Sum.inr (0, j) : BombVertex n m) ∈ U then A else 0) =
      ((pairCount U true true : ℝ) + pairCount U true false) • A := by
  have := L3 U A A; simp only [ite_self] at this; rw [this, add_smul]
theorem L3s' (U : Finset (BombVertex n m)) (A : E) :
    (∑ j, if (Sum.inr (1, j) : BombVertex n m) ∈ U then A else 0) =
      ((pairCount U true true : ℝ) + pairCount U false true) • A := by
  have := L3' U A A; simp only [ite_self] at this; rw [this, add_smul]
end Lsat
theorem D_Xhub (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (0, i)) - bombCounts (U, M) =
      ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) + hubClassCount U 1 + 1 +
        ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5)) := by
  have ha : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U := hS.1 i hv
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).Nonempty := by
    refine ⟨Sum.inl (2, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨ha, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).card : ℝ) =
      (if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) + hubClassCount U 1 + 1 +
        ((pairCount U true true : ℝ) + pairCount U true false) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Xhub n σ κ U i (fun _ => (1 : ℝ)), L1k κ U 0 i hv, L1, if_pos ha, L3s]
    simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard]
  rw [nbr_Xhub n σ κ U i (selfDel (U.erase (Sum.inl (0, i))))]
  have p1 : (∑ i' : Fin n, if ((Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if ((Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h.1, h.2.2]
    · rfl
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have p3 : (if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (2, i)) else 0) = ev 2 := by
    simp [selfDel, Finset.mem_erase, ha]
  have p4 : (∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inr (0, j)) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U
      then (if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then ev 4 - ev 6 else ev 5)
      else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h h' <;> simp_all [selfDel, Finset.mem_erase]
  rw [p1, p2, p3, p4, L1k κ U 0 i hv, L1, L3]
  have : selfDel U (Sum.inl (0, i)) = ev 0 := by simp [selfDel, hv]
  rw [this]; abel
theorem D_Yhub (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (1, i)) - bombCounts (U, M) =
      ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) + (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6)) := by
  have ha : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U := hS.2.1 i hv
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).Nonempty := by
    refine ⟨Sum.inl (3, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨ha, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).card : ℝ) =
      (hubClassCount U 0 : ℝ) + (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Yhub n σ κ U i (fun _ => (1 : ℝ)), L1k κ U 1 i hv, L1, if_pos ha, L3s']
    simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard]
  rw [nbr_Yhub n σ κ U i (selfDel (U.erase (Sum.inl (1, i))))]
  have p1 : (∑ i' : Fin n, if ((Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if ((Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h.1, h.2.2]
    · rfl
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have p3 : (if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (3, i)) else 0) = ev 3 := by
    simp [selfDel, Finset.mem_erase, ha]
  have p4 : (∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inr (1, j)) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U
      then (if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then ev 4 - ev 5 else ev 6)
      else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h h' <;> simp_all [selfDel, Finset.mem_erase]
  rw [p1, p2, p3, p4, L1k κ U 1 i hv, L1, L3']
  have : selfDel U (Sum.inl (1, i)) = ev 1 := by simp [selfDel, hv]
  rw [this]; abel
theorem D_Xatt (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) = ev 7 - ev 2 - ev 0 := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).Nonempty := by
    refine ⟨Sum.inl (0, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hh, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) = 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Xant n σ κ U i (fun _ => (1 : ℝ)), if_pos hh]
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Xant n σ κ U i (selfDel (U.erase (Sum.inl (2, i)))), if_pos hh]
  have h1 : selfDel (U.erase (Sum.inl (2, i))) (Sum.inl (0, i)) = ev 0 := by
    simp [selfDel, Finset.mem_erase, hh]
  have h2 : selfDel U (Sum.inl (2, i)) = ev 2 := by simp [selfDel, hv]
  rw [h1, h2, inv_one, one_smul]; abel
theorem D_Yatt (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) = ev 7 - ev 3 - ev 1 := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).Nonempty := by
    refine ⟨Sum.inl (1, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hh, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) = 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Yant n σ κ U i (fun _ => (1 : ℝ)), if_pos hh]
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Yant n σ κ U i (selfDel (U.erase (Sum.inl (3, i)))), if_pos hh]
  have h1 : selfDel (U.erase (Sum.inl (3, i))) (Sum.inl (1, i)) = ev 1 := by
    simp [selfDel, Finset.mem_erase, hh]
  have h2 : selfDel U (Sum.inl (3, i)) = ev 3 := by simp [selfDel, hv]
  rw [h1, h2, inv_one, one_smul]; abel
theorem D_Xiso (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (i : Fin n)
    (hv : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) = -ev 2 := by
  have hN : ¬ (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).Nonempty := by
    intro hne
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), (1 : ℝ) := by simp
    rw [nbr_Xant n σ κ U i (fun _ => (1 : ℝ)), if_neg hh] at h1
    have h3 := Nat.cast_eq_zero.mp h1; have := hne.card_pos; omega
  rw [after_empty n σ κ _ _ hN]
  dsimp only
  rw [counts_erase]
  have h2 : selfDel U (Sum.inl (2, i)) = ev 2 := by simp [selfDel, hv]
  rw [h2]; abel
theorem D_Yiso (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (i : Fin n)
    (hv : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) = -ev 3 := by
  have hN : ¬ (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).Nonempty := by
    intro hne
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), (1 : ℝ) := by simp
    rw [nbr_Yant n σ κ U i (fun _ => (1 : ℝ)), if_neg hh] at h1
    have h3 := Nat.cast_eq_zero.mp h1; have := hne.card_pos; omega
  rw [after_empty n σ κ _ _ hN]
  dsimp only
  rw [counts_erase]
  have h2 : selfDel U (Sum.inl (3, i)) = ev 3 := by simp [selfDel, hv]
  rw [h2]; abel
theorem D_Pint (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (j : Fin (satellites σ n))
    (hv : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) =
      ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 + ev 6) := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).Nonempty := by
    refine ⟨Sum.inr (1, j), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hq, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
      (hubClassCount U 0 : ℝ) + 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), (1 : ℝ) := by simp
    rw [h1, nbr_P n σ κ U j (fun _ => (1 : ℝ)), L1, if_pos hq]; simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_P n σ κ U j (selfDel (U.erase (Sum.inr (0, j)))), if_pos hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (0, j))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h1 : selfDel (U.erase (Sum.inr (0, j))) (Sum.inr (1, j)) = ev 6 := by
    simp [selfDel, Finset.mem_erase, hq]
  have h2 : selfDel U (Sum.inr (0, j)) = ev 4 - ev 6 := by simp [selfDel, hv, hq]
  rw [p2, L1, h1, h2]; abel
theorem D_Qint (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (j : Fin (satellites σ n))
    (hv : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) =
      ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 1 : ℝ) • ev 1 + ev 5) := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).Nonempty := by
    refine ⟨Sum.inr (0, j), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hq, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
      (hubClassCount U 1 : ℝ) + 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), (1 : ℝ) := by simp
    rw [h1, nbr_Q n σ κ U j (fun _ => (1 : ℝ)), L1, if_pos hq]; simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Q n σ κ U j (selfDel (U.erase (Sum.inr (1, j)))), if_pos hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (1, j))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h1 : selfDel (U.erase (Sum.inr (1, j))) (Sum.inr (0, j)) = ev 5 := by
    simp [selfDel, Finset.mem_erase, hq]
  have h2 : selfDel U (Sum.inr (1, j)) = ev 4 - ev 5 := by simp [selfDel, hv, hq]
  rw [p2, L1, h1, h2]; abel
theorem D_Plone (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (j : Fin (satellites σ n))
    (hv : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) =
      ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ • ((hubClassCount U 0 : ℝ) • ev 0) := by
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
      (hubClassCount U 0 : ℝ) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), (1 : ℝ) := by simp
    rw [h1, nbr_P n σ κ U j (fun _ => (1 : ℝ)), L1, if_neg hq]; simp
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).Nonempty := by
    apply Finset.card_pos.mp
    have : (1 : ℝ) ≤ hubClassCount U 0 := by exact_mod_cast hX
    have h2 : (0 : ℝ) < (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card := by
      rw [hcard]; linarith
    exact_mod_cast h2
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_P n σ κ U j (selfDel (U.erase (Sum.inr (0, j)))), if_neg hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (0, j))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h2 : selfDel U (Sum.inr (0, j)) = ev 5 := by simp [selfDel, hv, hq]
  rw [p2, L1, h2, add_zero]; abel
theorem D_Qlone (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hY : 1 ≤ hubClassCount U 1) (j : Fin (satellites σ n))
    (hv : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) =
      ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ • ((hubClassCount U 1 : ℝ) • ev 1) := by
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
      (hubClassCount U 1 : ℝ) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), (1 : ℝ) := by simp
    rw [h1, nbr_Q n σ κ U j (fun _ => (1 : ℝ)), L1, if_neg hq]; simp
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).Nonempty := by
    apply Finset.card_pos.mp
    have : (1 : ℝ) ≤ hubClassCount U 1 := by exact_mod_cast hY
    have h2 : (0 : ℝ) < (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card := by
      rw [hcard]; linarith
    exact_mod_cast h2
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Q n σ κ U j (selfDel (U.erase (Sum.inr (1, j)))), if_neg hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (1, j))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h2 : selfDel U (Sum.inr (1, j)) = ev 6 := by simp [selfDel, hv, hq]
  rw [p2, L1, h2, add_zero]; abel
theorem sum_over_U {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (g : BombVertex n (satellites σ n) → E) :
    ∑ v ∈ U, g v = ∑ v, if v ∈ U then g v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext v; simp
theorem card_U (U : Finset (BombVertex n (satellites σ n))) (_hinv0 : ∀ i : Fin n,
    (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ U →
      (Sum.inl ((2 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ U) :
    (U.card : ℝ) = activeMass (bombCounts (U, ∅)) := by
  have h1 : (U.card : ℝ) = ∑ v ∈ U, (1 : ℝ) := by simp
  rw [h1, sum_over_U, sum_univ_bomb, L1, L1, L1, L1, L3s, L3s']
  simp [activeMass, bombCounts]; ring
theorem sum_D (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (hY : 1 ≤ hubClassCount U 1) :
    ∑ v ∈ U, (afterVec n σ κ (U, M) v - bombCounts (U, M)) =
      (hubClassCount U 0 : ℝ) • (ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) +
        hubClassCount U 1 + 1 + ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5))) +
      (hubClassCount U 1 : ℝ) • (ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) +
        (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6))) +
      ((hubClassCount U 0 : ℝ) • (ev 7 - ev 2 - ev 0) +
        ((hubClassCount U 2 : ℝ) - hubClassCount U 0) • (-ev 2)) +
      ((hubClassCount U 1 : ℝ) • (ev 7 - ev 3 - ev 1) +
        ((hubClassCount U 3 : ℝ) - hubClassCount U 1) • (-ev 3)) +
      ((pairCount U true true : ℝ) • (ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 + ev 6)) +
        (pairCount U true false : ℝ) • (ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ •
          ((hubClassCount U 0 : ℝ) • ev 0))) +
      ((pairCount U true true : ℝ) • (ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 1 : ℝ) • ev 1 + ev 5)) +
        (pairCount U false true : ℝ) • (ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ •
          ((hubClassCount U 1 : ℝ) • ev 1))) := by
  rw [sum_over_U, sum_univ_bomb]
  have c0 : (∑ i : Fin n, if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (0, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then
      (ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) +
        hubClassCount U 1 + 1 + ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5))) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U
    · simp only [h, ↓reduceIte]; exact D_Xhub n σ κ U M hS i h
    · simp only [h, ↓reduceIte]
  have c1 : (∑ i : Fin n, if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (1, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then
      (ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) +
        (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6))) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U
    · simp only [h, ↓reduceIte]; exact D_Yhub n σ κ U M hS i h
    · simp only [h, ↓reduceIte]
  have c2 : (∑ i : Fin n, if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then ev 7 - ev 2 - ev 0 else -ev 2)
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Xatt n σ κ U M hS i h h'
    · exact D_Xiso n σ κ U M i h h'
  have c3 : (∑ i : Fin n, if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then ev 7 - ev 3 - ev 1 else -ev 3)
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Yatt n σ κ U M hS i h h'
    · exact D_Yiso n σ κ U M i h h'
  have c4 : (∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
          ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
            ((hubClassCount U 0 : ℝ) • ev 0 + ev 6)
        else ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ • ((hubClassCount U 0 : ℝ) • ev 0))
        else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Pint n σ κ U M hS j h h'
    · exact D_Plone n σ κ U M hS hX j h h'
  have c5 : (∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
          ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
            ((hubClassCount U 1 : ℝ) • ev 1 + ev 5)
        else ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ • ((hubClassCount U 1 : ℝ) • ev 1))
        else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Qint n σ κ U M hS j h h'
    · exact D_Qlone n σ κ U M hS hY j h h'
  rw [c0, c1, c2, c3, c4, c5, L1, L1, L2 U 0 2 hS.1, L2 U 1 3 hS.2.1, L3, L3']
theorem drift_vec (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (hY : 1 ≤ hubClassCount U 1) (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none (U, M)) (fun S' => bombCounts S' i) - bombCounts (U, M) i =
      ((U.card : ℝ)⁻¹ • ∑ v ∈ U, (afterVec n σ κ (U, M) v - bombCounts (U, M))) i := by
  have hU : U.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne; simp [hubClassCount] at hX
  rw [pexp_counts n σ κ _ hU i]
  have hc : (U.card : ℝ) ≠ 0 := by have := hU.card_pos; positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]
  simp
end FLHelp_drift
open FLHelp_drift in
theorem FluidGreedyMatching.CliqueBomb.fl_drift (σ : ℝ) (κ : Bool) (n : ℕ)
    (S : RunState (BombVertex n (satellites σ n))) (hS : BombInv S)
    (h0 : 1 ≤ hubClassCount S.1 0) (h1 : 1 ≤ hubClassCount S.1 1) (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none S) (fun S' => bombCounts S' i) - bombCounts S i =
      exactDrift κ (bombCounts S) i := by
  obtain ⟨U, M⟩ := S
  rw [drift_vec n σ κ U M hS h0 h1 i, sum_D n σ κ U M hS h0 h1, card_U n σ U hS.1]
  have hb : ∀ M' : Finset (Sym2 (BombVertex n (satellites σ n))), bombCounts (U, M') =
      ![(hubClassCount U 0 : ℝ), (hubClassCount U 1 : ℝ), (hubClassCount U 2 : ℝ),
        (hubClassCount U 3 : ℝ), (pairCount U true true : ℝ), (pairCount U true false : ℝ),
        (pairCount U false true : ℝ), (M'.card : ℝ)] := fun _ => rfl
  rw [hb, hb]
  have hX : (1 : ℝ) ≤ hubClassCount U 0 := by exact_mod_cast h0
  have hY : (1 : ℝ) ≤ hubClassCount U 1 := by exact_mod_cast h1
  have hW0 : (0 : ℝ) ≤ hubClassCount U 2 := by positivity
  have hW1 : (0 : ℝ) ≤ hubClassCount U 3 := by positivity
  have hN11 : (0 : ℝ) ≤ pairCount U true true := by positivity
  have hN10 : (0 : ℝ) ≤ pairCount U true false := by positivity
  have hN01 : (0 : ℝ) ≤ pairCount U false true := by positivity
  generalize (hubClassCount U 0 : ℝ) = HX at *
  generalize (hubClassCount U 1 : ℝ) = HY at *
  generalize (hubClassCount U 2 : ℝ) = WX at *
  generalize (hubClassCount U 3 : ℝ) = WY at *
  generalize (pairCount U true true : ℝ) = N11 at *
  generalize (pairCount U true false : ℝ) = N10 at *
  generalize (pairCount U false true : ℝ) = N01 at *
  have nz0 : HX + HY + WX + WY + 2 * N11 + N10 + N01 ≠ 0 := ne_of_gt (by linarith)
  have nz1 : HX + 1 + (N11 + N01) ≠ 0 := ne_of_gt (by linarith)
  have nz2 : HY + 1 + (N11 + N10) ≠ 0 := ne_of_gt (by linarith)
  have nz3 : HX - 1 + HY + 1 + (N11 + N10) ≠ 0 := ne_of_gt (by linarith)
  have nz4 : HX + (HY - 1) + 1 + (N11 + N01) ≠ 0 := ne_of_gt (by linarith)
  have nz5 : HX + 1 ≠ 0 := ne_of_gt (by linarith)
  have nz6 : HY + 1 ≠ 0 := ne_of_gt (by linarith)
  have nz7 : HX ≠ 0 := ne_of_gt (by linarith)
  have nz8 : HY ≠ 0 := ne_of_gt (by linarith)
  have nz9 : 1 + HX + N11 + N01 ≠ 0 := ne_of_gt (by linarith)
  have nz10 : 1 + HY + N11 + N10 ≠ 0 := ne_of_gt (by linarith)
  have nz11 : HX + HY + N11 + N10 ≠ 0 := ne_of_gt (by linarith)
  have nz12 : HY + HX + N11 + N01 ≠ 0 := ne_of_gt (by linarith)
  fin_cases i <;> cases κ <;> simp [exactDrift, activeMass, ev, Pi.single_apply]
  all_goals field_simp
  all_goals ring
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_endphase
open FluidGreedyMatching.CliqueBomb
variable {V : Type} [Fintype V] [DecidableEq V]
theorem mem_activeNeighbors (G : SimpleGraph V) (U : Finset V) (v w : V) :
    w ∈ activeNeighbors G U v ↔ w ∈ U ∧ G.Adj v w := by
  unfold activeNeighbors; simp [Finset.mem_filter]
theorem step_support (G : SimpleGraph V) (S S' : RunState V)
    (h : stepLaw G none S S' ≠ 0) :
    (S.1 = ∅ ∧ S' = S) ∨ ∃ v ∈ S.1,
      (activeNeighbors G S.1 v = ∅ ∧ S' = (S.1.erase v, S.2)) ∨
      ∃ w ∈ activeNeighbors G S.1 v, S' = ((S.1.erase v).erase w, insert s(v, w) S.2) := by
  rw [← PMF.mem_support_iff] at h
  unfold stepLaw at h
  by_cases hU : S.1.Nonempty
  · rw [dif_pos hU, PMF.mem_support_bind_iff] at h
    obtain ⟨v, hv, h⟩ := h
    rw [PMF.mem_support_uniformOfFinset_iff] at hv
    right
    refine ⟨v, hv, ?_⟩
    dsimp only at h
    by_cases hN : (activeNeighbors G S.1 v).Nonempty
    · rw [dif_pos hN, PMF.mem_support_map_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      rw [PMF.mem_support_uniformOfFinset_iff] at hw
      exact Or.inr ⟨w, hw, rfl⟩
    · rw [dif_neg hN, PMF.mem_support_pure_iff] at h
      exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hN, h⟩
  · rw [dif_neg hU, PMF.mem_support_pure_iff] at h
    exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hU, h⟩
theorem iterLaw_succ_ne {α : Type} (step : α → PMF α) (x y : α) (s : ℕ)
    (h : iterLaw step x (s + 1) y ≠ 0) : ∃ z, iterLaw step x s z ≠ 0 ∧ step z y ≠ 0 := by
  rw [← PMF.mem_support_iff] at h
  simp only [iterLaw] at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨z, hz, hy⟩ := h
  exact ⟨z, (PMF.mem_support_iff _ _).mp hz, (PMF.mem_support_iff _ _).mp hy⟩
theorem iterLaw_zero_ne {α : Type} (step : α → PMF α) (x y : α)
    (h : iterLaw step x 0 y ≠ 0) : y = x := by
  rw [← PMF.mem_support_iff] at h
  simp only [iterLaw] at h
  simpa using h
theorem terminates (G : SimpleGraph V) (S S' : RunState V) (s : ℕ)
    (h : iterLaw (stepLaw G none) S s S' ≠ 0) : S'.1 = ∅ ∨ S'.1.card + s ≤ S.1.card := by
  induction s generalizing S' with
  | zero => right; rw [iterLaw_zero_ne _ _ _ h]; simp
  | succ s ih =>
    obtain ⟨Z, hZ, hst⟩ := iterLaw_succ_ne _ _ _ _ h
    rcases step_support G Z S' hst with ⟨h1, rfl⟩ | ⟨v, hv, ⟨_, rfl⟩ | ⟨w, hw, rfl⟩⟩
    · exact Or.inl h1
    · rcases ih Z hZ with h2 | h2
      · rw [h2] at hv; simp at hv
      · right; have := Finset.card_erase_of_mem hv
        have h3 : 0 < Z.1.card := Finset.card_pos.mpr ⟨v, hv⟩
        simp only; omega
    · rcases ih Z hZ with h2 | h2
      · rw [h2] at hv; simp at hv
      · right
        have h4 := Finset.card_erase_of_mem hv
        have h5 := Finset.card_erase_le (s := Z.1.erase v) (a := w)
        have h3 : 0 < Z.1.card := Finset.card_pos.mpr ⟨v, hv⟩
        simp only; omega
def IsHub {n m : ℕ} (x : BombVertex n m) : Prop :=
  ∃ i : Fin n, x = Sum.inl ((0 : Fin 4), i) ∨ x = Sum.inl ((1 : Fin 4), i)
theorem bomb_edge_class (σ : ℝ) (κ : Bool) (n : ℕ) (e : Sym2 (BombVertex n (satellites σ n)))
    (he : e ∈ (doubleBomb σ κ n).edgeSet) :
    (∃ x ∈ e, IsHub x) ∨ ∃ j, e = s(Sum.inr ((0 : Fin 2), j), Sum.inr ((1 : Fin 2), j)) := by
  induction e using Sym2.ind with
  | _ v w =>
  rw [SimpleGraph.mem_edgeSet] at he
  by_cases hv : IsHub v
  · exact Or.inl ⟨v, Sym2.mem_mk_left _ _, hv⟩
  by_cases hw : IsHub w
  · exact Or.inl ⟨w, Sym2.mem_mk_right _ _, hw⟩
  right
  unfold IsHub at hv hw
  push Not at hv hw
  rcases v with ⟨c, i⟩ | ⟨c, i⟩ <;> rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · have h1 := hv i; have h2 := hw j
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h1 h2
    exfalso; grind
  · have h1 := hv i
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h1
    exfalso; grind
  · have h2 := hw j
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h2
    exfalso; grind
  · simp only [doubleBomb, bombEdge, ne_eq] at he
    rcases he with ⟨_, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, Sym2.eq_swap⟩
theorem bomb_pair_unique (σ : ℝ) (κ : Bool) (n : ℕ) (e : Sym2 (BombVertex n (satellites σ n)))
    (he : e ∈ (doubleBomb σ κ n).edgeSet) (a b : Fin 2) (j j' : Fin (satellites σ n))
    (h1 : Sum.inr (a, j) ∈ e) (h2 : Sum.inr (b, j') ∈ e) : j = j' := by
  by_cases hne : (Sum.inr (a, j) : BombVertex n (satellites σ n)) = Sum.inr (b, j')
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at hne; exact hne.2
  have := (Sym2.mem_and_mem_iff hne).mp ⟨h1, h2⟩
  subst this
  rw [SimpleGraph.mem_edgeSet] at he
  simp only [doubleBomb, bombEdge, ne_eq] at he
  rcases he with ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · exact h
  · exact h.symm
theorem bomb_pair_adj (σ : ℝ) (κ : Bool) (n : ℕ) (j : Fin (satellites σ n)) :
    (doubleBomb σ κ n).Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)) := by
  simp [doubleBomb, bombEdge]
def PInv {n m : ℕ} (G : SimpleGraph (BombVertex n m)) (S S' : RunState (BombVertex n m)) : Prop :=
  S'.1 ⊆ S.1 ∧ S.2 ⊆ S'.2 ∧
  (∀ e ∈ S'.2, e ∉ S.2 → e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S.1 ∧ x ∉ S'.1) ∧
  (∀ e ∈ S'.2, ∀ e' ∈ S'.2, e ∉ S.2 → e' ∉ S.2 → ∀ x, x ∈ e → x ∈ e' → e = e') ∧
  (∀ j : Fin m, (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ S.1 →
    (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ S.1 →
    ((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ S'.1 ∧
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ S'.1) ∨
    ∃ e ∈ S'.2, e ∉ S.2 ∧ ((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ e ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ e))
theorem pinv_refl {n m : ℕ} (G : SimpleGraph (BombVertex n m)) (S : RunState (BombVertex n m)) :
    PInv G S S := by
  refine ⟨subset_rfl, subset_rfl, fun e he h => absurd he h, fun e he _ _ h => absurd he h, ?_⟩
  intro j h0 h1; exact Or.inl ⟨h0, h1⟩
theorem pinv_step {n m : ℕ} (G : SimpleGraph (BombVertex n m))
    (hpair : ∀ j : Fin m, G.Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)))
    (S Z S' : RunState (BombVertex n m)) (H0 : ∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1)
    (hI : PInv G S Z) (hst : stepLaw G none Z S' ≠ 0) : PInv G S S' := by
  obtain ⟨hsub, hsub2, hc, hd, he⟩ := hI
  rcases step_support G Z S' hst with ⟨_, rfl⟩ | ⟨v, hv, ⟨hN, rfl⟩ | ⟨w, hw, rfl⟩⟩
  · exact ⟨hsub, hsub2, hc, hd, he⟩
  · refine ⟨(Finset.erase_subset _ _).trans hsub, hsub2, ?_, hd, ?_⟩
    · intro e h1 h2
      obtain ⟨h3, h4⟩ := hc e h1 h2
      exact ⟨h3, fun x hx => ⟨(h4 x hx).1, fun hx' => (h4 x hx).2 (Finset.mem_of_mem_erase hx')⟩⟩
    · intro j h0 h1
      rcases he j h0 h1 with ⟨h2, h3⟩ | h2
      · left
        have hv0 : v ≠ Sum.inr ((0 : Fin 2), j) := by
          rintro rfl
          have : Sum.inr ((1 : Fin 2), j) ∈ activeNeighbors G Z.1 (Sum.inr ((0 : Fin 2), j)) :=
            (mem_activeNeighbors _ _ _ _).2 ⟨h3, hpair j⟩
          rw [hN] at this; simp at this
        have hv1 : v ≠ Sum.inr ((1 : Fin 2), j) := by
          rintro rfl
          have : Sum.inr ((0 : Fin 2), j) ∈ activeNeighbors G Z.1 (Sum.inr ((1 : Fin 2), j)) :=
            (mem_activeNeighbors _ _ _ _).2 ⟨h2, (hpair j).symm⟩
          rw [hN] at this; simp at this
        exact ⟨Finset.mem_erase.2 ⟨hv0.symm, h2⟩, Finset.mem_erase.2 ⟨hv1.symm, h3⟩⟩
      · exact Or.inr h2
  · rw [mem_activeNeighbors] at hw
    obtain ⟨hwZ, hadj⟩ := hw
    have hvS : v ∈ S.1 := hsub hv
    have hwS : w ∈ S.1 := hsub hwZ
    have hnew : s(v, w) ∉ S.2 := fun h => H0 _ h v (Sym2.mem_mk_left _ _) hvS
    have hsub' : (Z.1.erase v).erase w ⊆ Z.1 :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    refine ⟨hsub'.trans hsub, hsub2.trans (Finset.subset_insert _ _), ?_, ?_, ?_⟩
    · intro e h1 h2
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · refine ⟨(SimpleGraph.mem_edgeSet _).2 hadj, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ⟨hvS, fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl⟩
        · exact ⟨hwS, fun h => (Finset.mem_erase.1 h).1 rfl⟩
      · obtain ⟨h3, h4⟩ := hc e h1 h2
        exact ⟨h3, fun x hx => ⟨(h4 x hx).1, fun hx' => (h4 x hx).2 (hsub' hx')⟩⟩
    · have key : ∀ e ∈ Z.2, e ∉ S.2 → ∀ x, x ∈ s(v, w) → x ∈ e → False := by
        intro e h1 h2 x hx hxe
        have := ((hc e h1 h2).2 x hxe).2
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact this hv
        · exact this hwZ
      intro e h1 e' h1' h2 h2' x hx hx'
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h1' with rfl | h1'
      · rfl
      · exact (key e' h1' h2' x hx hx').elim
      · exact (key e h1 h2 x hx' hx).elim
      · exact hd e h1 e' h1' h2 h2' x hx hx'
    · intro j h0 h1
      rcases he j h0 h1 with ⟨h2, h3⟩ | ⟨e, h4, h5, h6⟩
      · by_cases hcov : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ s(v, w) ∨
            (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ s(v, w)
        · exact Or.inr ⟨s(v, w), Finset.mem_insert_self _ _, hnew, hcov⟩
        · left
          push Not at hcov
          obtain ⟨hc0, hc1⟩ := hcov
          rw [Sym2.mem_iff] at hc0 hc1
          push Not at hc0 hc1
          exact ⟨Finset.mem_erase.2 ⟨hc0.2, Finset.mem_erase.2 ⟨hc0.1, h2⟩⟩,
            Finset.mem_erase.2 ⟨hc1.2, Finset.mem_erase.2 ⟨hc1.1, h3⟩⟩⟩
      · exact Or.inr ⟨e, Finset.mem_insert_of_mem h4, h5, h6⟩
theorem pinv_iter {n m : ℕ} (G : SimpleGraph (BombVertex n m))
    (hpair : ∀ j : Fin m, G.Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)))
    (S : RunState (BombVertex n m)) (H0 : ∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) :
    ∀ (s : ℕ) (S' : RunState (BombVertex n m)), iterLaw (stepLaw G none) S s S' ≠ 0 →
      PInv G S S' := by
  intro s
  induction s with
  | zero => intro S' h; rw [iterLaw_zero_ne _ _ _ h]; exact pinv_refl G S
  | succ s ih =>
    intro S' h
    obtain ⟨Z, hZ, hst⟩ := iterLaw_succ_ne _ _ _ _ h
    exact pinv_step G hpair S Z S' H0 (ih Z hZ) hst
theorem count_final (σ : ℝ) (κ : Bool) (n : ℕ) (S S' : RunState (BombVertex n (satellites σ n)))
    (hI : PInv (doubleBomb σ κ n) S S') (hend : S'.1 = ∅) :
    |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
      (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1 := by
  classical
  obtain ⟨_, hsub2, hc, hd, he⟩ := hI
  set New := S'.2 \ S.2 with hNew
  have hcard : New.card + S.2.card = S'.2.card := Finset.card_sdiff_add_card_eq_card hsub2
  have memNew : ∀ e, e ∈ New ↔ e ∈ S'.2 ∧ e ∉ S.2 := fun e => Finset.mem_sdiff
  set J := Finset.univ.filter (fun j : Fin (satellites σ n) =>
    (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ S.1 ∧
    (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ S.1) with hJ
  have hJcard : pairCount S.1 true true = J.card := by
    unfold pairCount; rw [hJ]; congr 1; ext j; simp
  set A := Finset.univ.filter (fun i : Fin n =>
    (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ S.1) with hA
  set B := Finset.univ.filter (fun i : Fin n =>
    (Sum.inl ((1 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ S.1) with hB
  have hAcard : hubClassCount S.1 0 = A.card := by
    unfold hubClassCount; rw [hA]
  have hBcard : hubClassCount S.1 1 = B.card := by
    unfold hubClassCount; rw [hB]
  have hlow : J.card ≤ New.card := by
    have hcov : ∀ j ∈ J, ∃ e ∈ New, (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e := by
      intro j hj
      rw [hJ, Finset.mem_filter] at hj
      rcases he j hj.2.1 hj.2.2 with ⟨h1, _⟩ | ⟨e, h1, h2, h3⟩
      · rw [hend] at h1; simp at h1
      · exact ⟨e, (memNew e).2 ⟨h1, h2⟩, h3⟩
    let f : Fin (satellites σ n) → Sym2 (BombVertex n (satellites σ n)) := fun j =>
      if h : ∃ e ∈ New, (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e then h.choose
      else s(Sum.inr ((0 : Fin 2), j), Sum.inr ((0 : Fin 2), j))
    have hf : ∀ j ∈ J, f j ∈ New ∧ ((Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ f j ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ f j) := by
      intro j hj
      have h := hcov j hj
      simp only [f, dif_pos h]
      exact h.choose_spec
    refine Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1) ?_
    intro j hj j' hj' hjj
    obtain ⟨h1, h2⟩ := hf j hj
    obtain ⟨h1', h2'⟩ := hf j' hj'
    have hedge : f j ∈ (doubleBomb σ κ n).edgeSet := (hc _ ((memNew _).1 h1).1 ((memNew _).1 h1).2).1
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (Sum.inr (a, j) : BombVertex n (satellites σ n)) ∈ f j := by
      rcases h2 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (Sum.inr (b, j') : BombVertex n (satellites σ n)) ∈ f j := by
      rw [hjj]
      rcases h2' with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    exact bomb_pair_unique σ κ n _ hedge a b j j' ha hb
  have hup : New.card ≤ A.card + B.card + J.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := New) (fun e => ∃ x ∈ e, IsHub x)
    have hhub : (New.filter (fun e => ∃ x ∈ e, IsHub x)).card ≤ A.card + B.card := by
      have hsub : New.filter (fun e => ∃ x ∈ e, IsHub x) ⊆
          A.biUnion (fun i => New.filter (fun e =>
            (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ e)) ∪
          B.biUnion (fun i => New.filter (fun e =>
            (Sum.inl ((1 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ e)) := by
        intro e he'
        rw [Finset.mem_filter] at he'
        obtain ⟨heN, x, hx, i, hxi⟩ := he'
        have hxS := ((hc e ((memNew e).1 heN).1 ((memNew e).1 heN).2).2 x hx).1
        rcases hxi with rfl | rfl
        · apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          exact ⟨i, by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxS⟩,
            Finset.mem_filter.2 ⟨heN, hx⟩⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨i, by rw [hB, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxS⟩,
            Finset.mem_filter.2 ⟨heN, hx⟩⟩
      have hone : ∀ x : BombVertex n (satellites σ n),
          (New.filter (fun e => x ∈ e)).card ≤ 1 := by
        intro x
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter, memNew] at ha hb
        exact hd a ha.1.1 b hb.1.1 ha.1.2 hb.1.2 x ha.2 hb.2
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (∑ i ∈ A, 1) + ∑ i ∈ B, 1 := by
            gcongr
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hone _))
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hone _))
        _ = A.card + B.card := by simp
    have hpairs : (New.filter (fun e => ¬ ∃ x ∈ e, IsHub x)).card ≤ J.card := by
      have hsub : New.filter (fun e => ¬ ∃ x ∈ e, IsHub x) ⊆
          J.image (fun j => s(Sum.inr ((0 : Fin 2), j), Sum.inr ((1 : Fin 2), j))) := by
        intro e he'
        rw [Finset.mem_filter] at he'
        obtain ⟨heN, hnh⟩ := he'
        obtain ⟨hedge, hx⟩ := hc e ((memNew e).1 heN).1 ((memNew e).1 heN).2
        rcases bomb_edge_class σ κ n e hedge with h | ⟨j, rfl⟩
        · exact absurd h hnh
        · rw [Finset.mem_image]
          refine ⟨j, ?_, rfl⟩
          rw [hJ, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hx _ (Sym2.mem_mk_left _ _)).1,
            (hx _ (Sym2.mem_mk_right _ _)).1⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  rw [hJcard, hAcard, hBcard, ← hcard]
  push_cast
  rw [abs_le]
  constructor
  · have : (J.card : ℝ) ≤ New.card := by exact_mod_cast hlow
    have h0 : (0 : ℝ) ≤ A.card := by positivity
    have h1 : (0 : ℝ) ≤ B.card := by positivity
    linarith
  · have : (New.card : ℝ) ≤ A.card + B.card + J.card := by exact_mod_cast hup
    linarith
end FLHelp_endphase
open FluidGreedyMatching.CliqueBomb FLHelp_endphase in
theorem FluidGreedyMatching.CliqueBomb.fl_end_phase (σ : ℝ) (κ : Bool) (n : ℕ) :
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 →
      S'.1 = ∅ ∨ S'.1.card + s ≤ S.1.card) ∧
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      (∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) →
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 → S'.1 = ∅ →
      |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
        (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1) := by
  refine ⟨fun S S' s h => terminates _ S S' s h, fun S S' s H0 h hend => ?_⟩
  exact count_final σ κ n S S'
    (pinv_iter _ (bomb_pair_adj σ κ n) S H0 s S' h) hend
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_driftapprox
theorem div_approx {A B U u M N e : ℝ} (hN : 0 < N) (he : 0 < e) (hU : U = N * u)
    (hu : 2 * e ≤ u) (hAB : |A - N * B| ≤ M) : |A / U - B / u| ≤ M / (2 * e) / N := by
  have hu0 : 0 < u := by linarith
  have h1 : A / U - B / u = (A - N * B) / (N * u) := by
    rw [hU]; field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hN hu0)]
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hAB
  rw [div_div, div_le_div_iff₀ (mul_pos hN hu0) (mul_pos (by linarith) hN)]
  calc |A - N * B| * (2 * e * N) ≤ M * (N * u) := by
        apply mul_le_mul hAB (by nlinarith) (by positivity) hM
    _ = M * (N * u) := rfl
theorem abs_le_of_eq4 {x a b c d A B C D M : ℝ} (h : x = a + b + c + d) (ha : |a| ≤ A)
    (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (hM : A + B + C + D ≤ M) : |x| ≤ M := by
  rw [h]
  calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ M := by linarith
theorem abs_k_mul {k x X : ℝ} (hk : k = 0 ∨ k = 1) (h : |x| ≤ X) : |k * x| ≤ X := by
  rcases hk with rfl | rfl
  · simp; exact le_trans (abs_nonneg _) h
  · simpa using h
theorem abs_neg_le {x X : ℝ} (h : |x| ≤ X) : |-x| ≤ X := by rwa [abs_neg]
theorem L1 {N e η δ p P d : ℝ} (hN : 0 < N) (he : 0 < e) (hη : e ≤ η) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p) (hpP : p ≤ P) (hd : d = N * η + δ) :
    |N ^ 2 * p / d - N * p / η| ≤ P / e ^ 2 := by
  have hη0 : 0 < η := by linarith
  have hNη : 0 < N * η := mul_pos hN hη0
  have hd0 : 0 < d := by rw [hd]; linarith
  have h1 : N ^ 2 * p / d - N * p / η = -(N * p * δ / (η * d)) := by
    rw [hd]; field_simp; ring
  rw [h1, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hN.le hp0) hδ0)
    (mul_pos hη0 hd0).le)]
  rw [div_le_div_iff₀ (mul_pos hη0 hd0) (pow_pos he 2)]
  have hdη : N * η ≤ d := by rw [hd]; linarith
  have hee : e * e ≤ η * η := mul_le_mul hη hη he.le hη0.le
  calc N * p * δ * e ^ 2 ≤ N * P * 1 * (η * η) := by
        have hP0 : 0 ≤ P := le_trans hp0 hpP
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpP hN.le) hδ1 hδ0
          (mul_nonneg hN.le hP0)) (by nlinarith : e ^ 2 ≤ η * η) (pow_nonneg he.le 2)
          (by positivity)
        linarith
    _ = P * (η * (N * η)) := by ring
    _ ≤ P * (η * d) := by
        have hP0 : 0 ≤ P := le_trans hp0 hpP
        apply mul_le_mul_of_nonneg_left _ hP0
        exact mul_le_mul_of_nonneg_left hdη hη0.le
theorem L2 {N e η δ q Q d : ℝ} (hN : 0 < N) (he : 0 < e) (hη : e ≤ η) (hδ0 : 0 ≤ δ)
    (hq0 : 0 ≤ q) (hqQ : q ≤ Q) (hd : d = N * η + δ) :
    |N * q / d| ≤ Q / e := by
  have hη0 : 0 < η := by linarith
  have hd0 : 0 < d := by rw [hd]; nlinarith
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hd0 he]
  have hdη : N * e ≤ d := by rw [hd]; nlinarith
  have hQ0 : 0 ≤ Q := le_trans hq0 hqQ
  calc N * q * e ≤ N * Q * e := by gcongr
    _ = Q * (N * e) := by ring
    _ ≤ Q * d := mul_le_mul_of_nonneg_left hdη hQ0
theorem L3 {N e a b A : ℝ} (hN : 0 < N) (he : 0 < e) (hb : e ≤ b) (ha0 : 0 ≤ a)
    (haA : a ≤ A) : |N ^ 2 * (a * b) / (N * b + 1) - N * a| ≤ A / e := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < N * b + 1 := by positivity
  have h1 : N ^ 2 * (a * b) / (N * b + 1) - N * a = -(N * a / (N * b + 1)) := by
    field_simp; ring
  rw [h1, abs_neg]
  exact L2 hN he hb zero_le_one ha0 haA (by ring)
end FLHelp_driftapprox
open FluidGreedyMatching.CliqueBomb
open FLHelp_driftapprox
set_option maxHeartbeats 4000000 in
theorem FluidGreedyMatching.CliqueBomb.fl_drift_approx (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (c : Vec 8), 0 < N → inBox e (N⁻¹ • c) →
      ∀ i, |exactDrift κ c i - limDrift κ (N⁻¹ • c) i| ≤ C / N := by
  refine ⟨9 / e ^ 3 + 3 / e ^ 2, by positivity, ?_⟩
  intro N c hN hbox i
  obtain ⟨z, rfl⟩ : ∃ z : Vec 8, c = N • z :=
    ⟨N⁻¹ • c, by rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]⟩
  rw [smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at hbox ⊢
  obtain ⟨hb, he0, he1⟩ := hbox
  have hC : (2 * (9 / e ^ 2) + 2 * (3 / e)) / (2 * e) / N = (9 / e ^ 3 + 3 / e ^ 2) / N := by
    congr 1; field_simp
  rw [← hC]
  have hA : ∀ w : Vec 8, activeMass w = w 0 + w 1 + w 2 + w 3 + 2 * w 4 + w 5 + w 6 :=
    fun w => rfl
  obtain ⟨h0a, h0b⟩ := hb 0
  obtain ⟨h1a, h1b⟩ := hb 1
  obtain ⟨h2a, h2b⟩ := hb 2
  obtain ⟨h3a, h3b⟩ := hb 3
  obtain ⟨h4a, h4b⟩ := hb 4
  obtain ⟨h5a, h5b⟩ := hb 5
  obtain ⟨h6a, h6b⟩ := hb 6
  have hk : (if κ then (1:ℝ) else 0) = 0 ∨ (if κ then (1:ℝ) else 0) = 1 := by
    cases κ <;> simp
  fin_cases i <;>
    simp only [exactDrift, limDrift, hA, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    generalize (if κ then (1:ℝ) else 0) = k at hk ⊢ <;>
    generalize z 0 = a0 at * <;> generalize z 1 = a1 at * <;> generalize z 2 = a2 at * <;>
    generalize z 3 = a3 at * <;> generalize z 4 = a4 at * <;> generalize z 5 = a5 at * <;>
    generalize z 6 = a6 at *
  all_goals
    have hk0 : 0 ≤ k := by rcases hk with rfl | rfl <;> norm_num
    have hk1 : k ≤ 1 := by rcases hk with rfl | rfl <;> norm_num
    have hEX : e ≤ k * a0 + a1 + a4 + a5 := by nlinarith
    have hEY : e ≤ k * a1 + a0 + a4 + a6 := by nlinarith
    have hDX : 1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5 =
        N * (k * a0 + a1 + a4 + a5) + (1 - k) := by ring
    have hDY : 1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6 =
        N * (k * a1 + a0 + a4 + a6) + (1 - k) := by ring
    have hδ0 : 0 ≤ 1 - k := by linarith
    have hδ1 : 1 - k ≤ 1 := by linarith
    have hX0 : 0 ≤ 9 / e ^ 2 := by positivity
    have hY0 : 0 ≤ 3 / e := by positivity
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(k * (N ^ 2 * (a0 ^ 2) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5)
        - N * (a0 ^ 2) / (k * a0 + a1 + a4 + a5))) - k * (-(N * a0 / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5))))
      (b := -(N ^ 2 * (a0 * a1) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a0 * a1) / (k * a1 + a0 + a4 + a6)))
      (c := -(N ^ 2 * (a4 * a0) / (N * a0 + 1) - N * a4)) (d := 0)
      (A := (9 / e ^ 2) + (3 / e)) (B := (9 / e ^ 2)) (C := (3 / e)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · refine (abs_sub _ _).trans ?_
      refine add_le_add (abs_neg_le (abs_k_mul hk (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX))) ?_
      exact abs_k_mul hk (abs_neg_le (L2 hN he hEX hδ0 h0a h0b hDX))
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
    · exact abs_neg_le (L3 hN he he0 h4a h4b)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(k * (N ^ 2 * (a1 ^ 2) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 ^ 2) / (k * a1 + a0 + a4 + a6))) - k * (-(N * a1 / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6))))
      (b := -(N ^ 2 * (a0 * a1) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a1) / (k * a0 + a1 + a4 + a5)))
      (c := -(N ^ 2 * (a4 * a1) / (N * a1 + 1) - N * a4)) (d := 0)
      (A := (9 / e ^ 2) + (3 / e)) (B := (9 / e ^ 2)) (C := (3 / e)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · refine (abs_sub _ _).trans ?_
      refine add_le_add (abs_neg_le (abs_k_mul hk (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY))) ?_
      exact abs_k_mul hk (abs_neg_le (L2 hN he hEY hδ0 h1a h1b hDY))
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
    · exact abs_neg_le (L3 hN he he1 h4a h4b)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N * a0 / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5))) (b := 0) (c := 0) (d := 0)
      (A := (3 / e)) (B := 0) (C := 0) (D := 0) (by ring) ?_ (by simp) (by simp) (by simp) (by linarith)
    exact abs_neg_le (L2 hN he hEX hδ0 h0a h0b hDX)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N * a1 / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6))) (b := 0) (c := 0) (d := 0)
      (A := (3 / e)) (B := 0) (C := 0) (D := 0) (by ring) ?_ (by simp) (by simp) (by simp) (by linarith)
    exact abs_neg_le (L2 hN he hEY hδ0 h1a h1b hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N ^ 2 * (a0 * a4) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a4) / (k * a0 + a1 + a4 + a5))) (b := -(N ^ 2 * (a1 * a4) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a4) / (k * a1 + a0 + a4 + a6))) (c := 0) (d := 0)
      (A := (9 / e ^ 2)) (B := (9 / e ^ 2)) (C := 0) (D := 0) (by ring) ?_ ?_ (by simp) (by simp) (by linarith)
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := (N ^ 2 * (a1 * a4) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a4) / (k * a1 + a0 + a4 + a6))) (b := N ^ 2 * (a4 * a1) / (N * a1 + 1) - N * a4)
      (c := -(N ^ 2 * (a0 * a5) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a5) / (k * a0 + a1 + a4 + a5))) (d := 0)
      (A := (9 / e ^ 2)) (B := (3 / e)) (C := (9 / e ^ 2)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · exact L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY
    · exact L3 hN he he1 h4a h4b
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := (N ^ 2 * (a0 * a4) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a4) / (k * a0 + a1 + a4 + a5))) (b := N ^ 2 * (a4 * a0) / (N * a0 + 1) - N * a4)
      (c := -(N ^ 2 * (a1 * a6) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a6) / (k * a1 + a0 + a4 + a6))) (d := 0)
      (A := (9 / e ^ 2)) (B := (3 / e)) (C := (9 / e ^ 2)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · exact L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX
    · exact L3 hN he he0 h4a h4b
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := 0) (b := 0) (c := 0) (d := 0)
      (A := 0) (B := 0) (C := 0) (D := 0) (by ring) (by simp) (by simp) (by simp) (by simp) (by linarith)
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
namespace FLHelp_lipschitz
def LBx (e : ℝ) (f : Vec 8 → ℝ) : Prop :=
  ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
    (∀ z z', inBox e z → inBox e z' → |f z - f z'| ≤ L * ‖z - z'‖) ∧
    ∀ z, inBox e z → |f z| ≤ M
variable {e : ℝ}
theorem lbx_coord (i : Fin 8) : LBx e (fun z => z i) := by
  refine ⟨1, 3, zero_le_one, by norm_num, fun z z' _ _ => ?_, fun z hz => ?_⟩
  · rw [one_mul]
    have := norm_le_pi_norm (z - z') i
    simpa [Real.norm_eq_abs] using this
  · have := hz.1 i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
theorem lbx_const (c : ℝ) : LBx e (fun _ => c) :=
  ⟨0, |c|, le_refl _, abs_nonneg _, fun _ _ _ _ => by simp, fun _ _ => le_refl _⟩
theorem lbx_add {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z + g z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  refine ⟨L1 + L2, M1 + M2, by positivity, by positivity, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have := h1 z z' hz hz'; have := h2 z z' hz hz'
    calc |f z + g z - (f z' + g z')| = |(f z - f z') + (g z - g z')| := by ring_nf
      _ ≤ |f z - f z'| + |g z - g z'| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  · calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
      _ ≤ _ := add_le_add (b1 z hz) (b2 z hz)
theorem lbx_neg {f : Vec 8 → ℝ} (hf : LBx e f) : LBx e (fun z => -f z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  refine ⟨L1, M1, hL1, hM1, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have := h1 z z' hz hz'
    calc |-f z - -f z'| = |f z - f z'| := by rw [← abs_neg]; ring_nf
      _ ≤ _ := this
  · rw [abs_neg]; exact b1 z hz
theorem lbx_sub {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z - g z) := by
  have := lbx_add hf (lbx_neg hg)
  simpa [sub_eq_add_neg] using this
theorem lbx_mul {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z * g z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  refine ⟨M1 * L2 + M2 * L1, M1 * M2, by positivity, by positivity,
    fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have e1 := h1 z z' hz hz'; have e2 := h2 z z' hz hz'
    have c1 := b1 z hz; have c2 := b2 z' hz'
    have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
    calc |f z * g z - f z' * g z'| = |f z * (g z - g z') + g z' * (f z - f z')| := by ring_nf
      _ ≤ |f z * (g z - g z')| + |g z' * (f z - f z')| := abs_add_le _ _
      _ = |f z| * |g z - g z'| + |g z'| * |f z - f z'| := by rw [abs_mul, abs_mul]
      _ ≤ M1 * (L2 * ‖z - z'‖) + M2 * (L1 * ‖z - z'‖) := by
          apply add_le_add
          · exact mul_le_mul c1 e2 (abs_nonneg _) hM1
          · exact mul_le_mul c2 e1 (abs_nonneg _) hM2
      _ = _ := by ring
  · rw [abs_mul]; exact mul_le_mul (b1 z hz) (b2 z hz) (abs_nonneg _) hM1
theorem lbx_sq {f : Vec 8 → ℝ} (hf : LBx e f) : LBx e (fun z => f z ^ 2) := by
  have := lbx_mul hf hf
  simpa [pow_two] using this
theorem lbx_inv {g : Vec 8 → ℝ} (hg : LBx e g) (hpos : ∃ m > 0, ∀ z, inBox e z → m ≤ g z) :
    LBx e (fun z => (g z)⁻¹) := by
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  obtain ⟨m, hm, hmg⟩ := hpos
  refine ⟨L2 / m ^ 2, 1 / m, by positivity, by positivity, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have g1 := hmg z hz; have g2 := hmg z' hz'
    have p1 : 0 < g z := lt_of_lt_of_le hm g1
    have p2 : 0 < g z' := lt_of_lt_of_le hm g2
    have e2 := h2 z z' hz hz'
    have key : (g z)⁻¹ - (g z')⁻¹ = (g z' - g z) / (g z * g z') := by
      field_simp
    rw [key, abs_div, abs_of_pos (mul_pos p1 p2), abs_sub_comm]
    have hmm : m ^ 2 ≤ g z * g z' := by
      rw [pow_two]; exact mul_le_mul g1 g2 hm.le p1.le
    rw [div_le_iff₀ (mul_pos p1 p2)]
    calc |g z - g z'| ≤ L2 * ‖z - z'‖ := e2
      _ = L2 / m ^ 2 * ‖z - z'‖ * m ^ 2 := by field_simp
      _ ≤ L2 / m ^ 2 * ‖z - z'‖ * (g z * g z') :=
          mul_le_mul_of_nonneg_left hmm (by positivity)
  · have g1 := hmg z hz
    have p1 : 0 < g z := lt_of_lt_of_le hm g1
    rw [abs_of_pos (inv_pos.2 p1), one_div]
    exact inv_anti₀ hm g1
theorem lbx_div {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g)
    (hpos : ∃ m > 0, ∀ z, inBox e z → m ≤ g z) : LBx e (fun z => f z / g z) := by
  have := lbx_mul hf (lbx_inv hg hpos)
  simpa [div_eq_mul_inv] using this
end FLHelp_lipschitz
open FLHelp_lipschitz in
theorem FluidGreedyMatching.CliqueBomb.fl_limDrift_lipschitz (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z z' : Vec 8, inBox e z → inBox e z' →
      ∀ i, |limDrift κ z i - limDrift κ z' i| ≤ L * ‖z - z'‖ := by
  have hall : ∀ i : Fin 8, LBx e (fun z => limDrift κ z i) := by
    intro i
    cases κ <;> fin_cases i
    all_goals simp only [limDrift, activeMass, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
        Bool.false_eq_true, if_false, if_true, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals repeat' (first
        | exact lbx_const _
        | exact lbx_coord _
        | with_reducible apply lbx_div
        | with_reducible apply lbx_add
        | with_reducible apply lbx_sub
        | with_reducible apply lbx_mul
        | with_reducible apply lbx_neg
        | with_reducible apply lbx_sq)
    all_goals exact ⟨e, he, fun z hz => by
        obtain ⟨hb, h0, h1⟩ := hz
        have := (hb 0).1; have := (hb 1).1; have := (hb 2).1; have := (hb 3).1
        have := (hb 4).1; have := (hb 5).1; have := (hb 6).1
        linarith⟩
  choose L M hL _ hlip _ using hall
  refine ⟨∑ i, L i, Finset.sum_nonneg (fun i _ => hL i), fun z z' hz hz' i => ?_⟩
  calc |limDrift κ z i - limDrift κ z' i| ≤ L i * ‖z - z'‖ := hlip i z z' hz hz'
    _ ≤ (∑ j, L j) * ‖z - z'‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_trajprops
open FluidGreedyMatching.CliqueBomb
lemma gamma_pos (r : ℝ) (hr : 0 < r) : 0 < gamma r := by unfold gamma; positivity
lemma theta_deriv (r : ℝ) : HasDerivAt theta (Real.sqrt 3 / (2 * gamma r)) r := by
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : HasDerivAt (fun x : ℝ => (2 * x + 3) / Real.sqrt 3) (2 / Real.sqrt 3) r := by
    have := ((hasDerivAt_id r).const_mul 2).add_const 3 |>.div_const (Real.sqrt 3)
    simpa using this
  have := hu.arctan
  unfold theta
  convert this using 1
  have hg : 0 < 3 + (2 * r + 3) ^ 2 := by positivity
  unfold gamma
  field_simp
  rw [hs, div_eq_iff (by nlinarith)]
  ring
lemma gamma_deriv (r : ℝ) : HasDerivAt gamma (2 * r + 3) r := by
  have h1 := hasDerivAt_pow 2 r
  have h2 := (hasDerivAt_id' r).const_mul 3
  have h4 : HasDerivAt (fun x : ℝ => x ^ 2 + 3 * x + 3) (2 * r + 3) r :=
    ((h1.add h2).add_const 3).congr_deriv (by norm_num)
  exact h4
lemma hub_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt hubAsRatio (-(hubAsRatio r) * ((r ^ 2 + 4 * r + 6) / (r * gamma r))) r := by
  have hg := gamma_pos r hr
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hP : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (2 * r⁻¹ * (-(r ^ 2)⁻¹)) r := by
    have := (hasDerivAt_inv hr.ne').pow 2
    exact this.congr_deriv (by norm_num)
  have hA : HasDerivAt (fun x => Real.sqrt (gamma x / 7)) ((2 * r + 3) / 7 / (2 * Real.sqrt (gamma r / 7))) r :=
    ((gamma_deriv r).div_const 7).sqrt (by positivity)
  have hE : HasDerivAt (fun x => Real.exp ((theta x - theta 1) / Real.sqrt 3))
      (Real.exp ((theta r - theta 1) / Real.sqrt 3) * (Real.sqrt 3 / (2 * gamma r) / Real.sqrt 3)) r :=
    (((theta_deriv r).sub_const (theta 1)).div_const (Real.sqrt 3)).exp
  have hS : 0 < Real.sqrt (gamma r / 7) := by positivity
  have hS2 : Real.sqrt (gamma r / 7) ^ 2 = gamma r / 7 := Real.sq_sqrt (by positivity)
  have hA' : (2 * r + 3) / 7 / (2 * Real.sqrt (gamma r / 7)) =
      Real.sqrt (gamma r / 7) * (2 * r + 3) / (2 * gamma r) := by
    field_simp
    nlinarith [hS2]
  rw [hA'] at hA
  have key : HasDerivAt (fun x => x⁻¹ ^ 2 * Real.sqrt (gamma x / 7) *
      Real.exp ((theta x - theta 1) / Real.sqrt 3)) _ r := (hP.mul hA).mul hE
  simp only [Pi.mul_apply] at key
  unfold hubAsRatio
  convert key using 1
  · unfold gamma at *
    field_simp
    ring
noncomputable def Dvec (r h w : ℝ) : Vec 8 :=
  ![-h * ((r ^ 2 + 4 * r + 6) / (r * gamma r)), -h * ((r ^ 2 + 4 * r + 6) / (r * gamma r)),
    -w * ((r + 2) / (r * gamma r)), -w * ((r + 2) / (r * gamma r)),
    2 * (r * h) * (-h * (r + 3) / gamma r),
    (-h * (r + 3) / gamma r) * (1 - 2 * (r * h)),
    (-h * (r + 3) / gamma r) * (1 - 2 * (r * h)),
    h * (2 * (r + 2) ^ 2 / (r * gamma r))]
lemma alg (r h w μ : ℝ) (hr : 0 < r) (hh : 0 < h) (hw : 0 ≤ w) (i : Fin 8) :
    ((activeMass (![h, h, w, w, (r*h)^2, r*h - (r*h)^2, r*h - (r*h)^2, μ] : Vec 8) *
      ((r + 2) / (r * gamma r))) •
      limDrift true (![h, h, w, w, (r*h)^2, r*h - (r*h)^2, r*h - (r*h)^2, μ] : Vec 8)) i =
      Dvec r h w i := by
  have hg := gamma_pos r hr
  have hu : 0 < h + h + w + w + 2 * (r*h)^2 + (r*h - (r*h)^2) + (r*h - (r*h)^2) := by nlinarith
  have hη : 0 < 1 * h + h + (r*h)^2 + (r*h - (r*h)^2) := by nlinarith
  have hη' : 0 < 1 * h + h + (r*h)^2 + (r*h - (r*h)^2) := hη
  unfold gamma at *
  have e1 : h * 2 + h * r * 2 + w * 2 ≠ 0 := by nlinarith
  have e2 : 2 + r ≠ 0 := by linarith
  have e3 : r ^ 2 + 3 * r + 3 ≠ 0 := by linarith
  have e4 : r ≠ 0 := hr.ne'
  have e5 : h ≠ 0 := hh.ne'
  have e6 := hu.ne'
  have e7 : h + h + r * h ≠ 0 := by nlinarith
  have hU : h + h + w + w + 2 * (r * h) ^ 2 + (r * h - (r * h) ^ 2) + (r * h - (r * h) ^ 2)
      = 2 * (h + w + r * h) := by ring
  have hE : h + h + r * h = h * (2 + r) := by ring
  have e8 : h + w + r * h ≠ 0 := by nlinarith
  fin_cases i <;>
  simp [limDrift, activeMass, Dvec, gamma] <;>
  · rw [hU]
    try rw [hE]
    field_simp
    try ring
noncomputable def wf (r : ℝ) : ℝ := (gamma r / (7 * r ^ 2)) ^ ((1 : ℝ) / 3)
lemma trajR_eq (r : ℝ) : trajR r = ![hubAsRatio r, hubAsRatio r, wf r, wf r,
    (r * hubAsRatio r) ^ 2, r * hubAsRatio r - (r * hubAsRatio r) ^ 2,
    r * hubAsRatio r - (r * hubAsRatio r) ^ 2, ∫ x in (1 : ℝ)..r, exactIntegrand x] := rfl
lemma wf_pos (r : ℝ) (hr : 0 < r) : 0 < wf r := by
  have := gamma_pos r hr
  unfold wf; positivity
lemma hub_pos (r : ℝ) (hr : 0 < r) : 0 < hubAsRatio r := by
  have := gamma_pos r hr
  unfold hubAsRatio; positivity
lemma wf_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt wf (-wf r * ((r + 2) / (r * gamma r))) r := by
  have hg := gamma_pos r hr
  have h7 : HasDerivAt (fun x : ℝ => 7 * x ^ 2) (7 * (2 * r)) r := by
    have := (hasDerivAt_pow 2 r).const_mul 7
    exact this.congr_deriv (by norm_num)
  have hf : HasDerivAt (fun x => gamma x / (7 * x ^ 2)) _ r :=
    (gamma_deriv r).div h7 (by positivity)
  have hfr : gamma r / (7 * r ^ 2) ≠ 0 := by positivity
  have h2 := hf.rpow_const (p := (1 : ℝ) / 3) (Or.inl hfr)
  rw [Real.rpow_sub_one hfr] at h2
  unfold wf
  refine h2.congr_deriv ?_
  have hW : 0 < (gamma r / (7 * r ^ 2)) ^ ((1:ℝ) / 3) := by positivity
  generalize (gamma r / (7 * r ^ 2)) ^ ((1:ℝ) / 3) = W at *
  unfold gamma at *
  field_simp
  ring
lemma q_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => x * hubAsRatio x) (-hubAsRatio r * (r + 3) / gamma r) r := by
  have hg := gamma_pos r hr
  refine ((hasDerivAt_id' r).mul (hub_deriv r hr)).congr_deriv ?_
  unfold gamma at *
  field_simp
  ring
lemma exactIntegrand_contAt (r : ℝ) (hr : 0 < r) : ContinuousAt exactIntegrand r := by
  have hg := gamma_pos r hr
  have h1 := (hub_deriv r hr).continuousAt
  unfold exactIntegrand
  refine h1.mul (ContinuousAt.div (by fun_prop) ?_ ?_)
  · unfold gamma; fun_prop
  · exact (mul_pos hr hg).ne'
lemma exactIntegrand_contOn : ContinuousOn exactIntegrand (Set.Ioi 0) :=
  fun r hr => (exactIntegrand_contAt r hr).continuousWithinAt
lemma integral_deriv (g : ℝ → ℝ) (hgc : ContinuousOn g (Set.Ioi 0)) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => ∫ t in (1 : ℝ)..x, g t) (g r) r := by
  have hsub : Set.uIcc 1 r ⊆ Set.Ioi 0 := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · exact lt_of_lt_of_le one_pos h.1
    · exact lt_of_lt_of_le hr h.1
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hgc.mono hsub).intervalIntegrable
  · exact hgc.stronglyMeasurableAtFilter isOpen_Ioi r hr
  · exact hgc.continuousAt (isOpen_Ioi.mem_nhds hr)
lemma traj_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt trajR
      ((activeMass (trajR r) * ((r + 2) / (r * gamma r))) • limDrift true (trajR r)) r := by
  rw [hasDerivAt_pi]
  intro i
  rw [trajR_eq r, alg r _ _ _ hr (hub_pos r hr) (wf_pos r hr).le i]
  have hq := q_deriv r hr
  have hh := hub_deriv r hr
  have hw := wf_deriv r hr
  have hm := integral_deriv exactIntegrand exactIntegrand_contOn r hr
  fin_cases i <;> simp only [trajR_eq] <;> simp [Dvec]
  · exact hh.congr_deriv (by ring)
  · exact hh.congr_deriv (by ring)
  · exact hw.congr_deriv (by ring)
  · exact hw.congr_deriv (by ring)
  · exact (hq.pow 2).congr_deriv (by push_cast; ring)
  · exact (hq.sub (hq.pow 2)).congr_deriv (by push_cast; ring)
  · exact (hq.sub (hq.pow 2)).congr_deriv (by push_cast; ring)
  · exact hm
lemma anti_of_deriv (f f' : ℝ → ℝ) (hd : ∀ x, 1 ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, 1 < x → f' x ≤ 0) : AntitoneOn f (Set.Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hd x (le_of_lt hx)).hasDerivWithinAt
  · rw [interior_Ici] at hx
    exact hn x hx
lemma hub_anti : AntitoneOn hubAsRatio (Set.Ici 1) := by
  refine anti_of_deriv _ _ (fun x hx => hub_deriv x (by linarith)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have := hub_pos x hx0
  have := gamma_pos x hx0
  have : 0 < (x ^ 2 + 4 * x + 6) / (x * gamma x) := by positivity
  nlinarith
lemma q_anti : AntitoneOn (fun x => x * hubAsRatio x) (Set.Ici 1) := by
  refine anti_of_deriv _ _ (fun x hx => q_deriv x (by linarith)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have := hub_pos x hx0
  have := gamma_pos x hx0
  apply div_nonpos_of_nonpos_of_nonneg _ this.le
  nlinarith
lemma hub_one : hubAsRatio 1 = 1 := by
  simp [hubAsRatio, gamma]; norm_num
lemma wf_one : wf 1 = 1 := by
  simp [wf, gamma]; norm_num
lemma phi_anti : AntitoneOn (fun x => (∫ t in (1 : ℝ)..x, exactIntegrand t) + 2 * hubAsRatio x)
    (Set.Ici 1) := by
  refine anti_of_deriv _ (fun x => exactIntegrand x + 2 * (-hubAsRatio x * ((x ^ 2 + 4 * x + 6) / (x * gamma x))))
    (fun x hx => (integral_deriv exactIntegrand exactIntegrand_contOn x (by linarith)).add
      ((hub_deriv x (by linarith)).const_mul 2)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have h1 := hub_pos x hx0
  have h2 := gamma_pos x hx0
  have : exactIntegrand x + 2 * (-hubAsRatio x * ((x ^ 2 + 4 * x + 6) / (x * gamma x))) =
      -(4 * hubAsRatio x) / (x * gamma x) := by
    unfold exactIntegrand gamma at *
    field_simp
    ring
  rw [this]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith
lemma wf_le_one (r : ℝ) (hr : 1 ≤ r) : wf r ≤ 1 := by
  have hr0 : (0:ℝ) < r := by linarith
  have hg := gamma_pos r hr0
  unfold wf
  apply Real.rpow_le_one (by positivity) _ (by norm_num)
  rw [div_le_one (by positivity)]
  unfold gamma; nlinarith
lemma bounds (r : ℝ) (hr : 1 ≤ r) (i : Fin 8) : 0 ≤ trajR r i ∧ trajR r i ≤ 2 := by
  have hr0 : (0:ℝ) < r := by linarith
  have hh := hub_pos r hr0
  have hh1 : hubAsRatio r ≤ 1 := by
    have := hub_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    rwa [hub_one] at this
  have hq0 : 0 < r * hubAsRatio r := mul_pos hr0 hh
  have hq1 : r * hubAsRatio r ≤ 1 := by
    have := q_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    simp only [hub_one] at this; linarith
  have hw0 := wf_pos r hr0
  have hw1 := wf_le_one r hr
  have hμ0 : 0 ≤ ∫ t in (1 : ℝ)..r, exactIntegrand t := by
    apply intervalIntegral.integral_nonneg hr
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have := hub_pos u hu0
    have := gamma_pos u hu0
    unfold exactIntegrand; positivity
  have hμ2 : (∫ t in (1 : ℝ)..r, exactIntegrand t) + 2 * hubAsRatio r ≤ 2 := by
    have := phi_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    simp only [intervalIntegral.integral_same, hub_one] at this; linarith
  rw [trajR_eq]
  fin_cases i <;> simp <;> constructor <;> nlinarith
lemma am_eq (x : ℝ) : activeMass (trajR x) = 2 * hubAsRatio x + 2 * wf x + 2 * (x * hubAsRatio x) := by
  rw [trajR_eq]; simp [activeMass]; ring
lemma ms_contOn : ContinuousOn (fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x))) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  have hg := gamma_pos x hx0
  apply ContinuousAt.continuousWithinAt
  simp only [am_eq]
  have c1 := (hub_deriv x hx0).continuousAt
  have c2 := (wf_deriv x hx0).continuousAt
  have c3 := (q_deriv x hx0).continuousAt
  refine ((c1.const_mul 2).add (c2.const_mul 2) |>.add (c3.const_mul 2)).mul
    (ContinuousAt.div (by fun_prop) ?_ (mul_pos hx0 hg).ne')
  unfold gamma; fun_prop
lemma integral_le_six (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in (1 : ℝ)..R, activeMass (trajR x) * ((x + 2) / (x * gamma x)) ≤ 6 := by
  set g := fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x)) with hgdef
  have hanti : AntitoneOn (fun y => (∫ x in (1 : ℝ)..y, g x) + activeMass (trajR y)) (Set.Ici 1) := by
    refine anti_of_deriv _ (fun y => g y + (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
        + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)))
      (fun y hy => ?_) (fun y hy => ?_)
    · have hy0 : (0:ℝ) < y := by linarith
      have hm : HasDerivAt (fun y => activeMass (trajR y))
          (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
          + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)) y := by
        simp only [am_eq]
        exact (((hub_deriv y hy0).const_mul 2).add ((wf_deriv y hy0).const_mul 2)).add
          ((q_deriv y hy0).const_mul 2)
      exact (integral_deriv g ms_contOn y hy0).add hm
    · have hy0 : (0:ℝ) < y := by linarith
      have h1 := hub_pos y hy0
      have h2 := gamma_pos y hy0
      have h3 := wf_pos y hy0
      have : g y + (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
        + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)) =
          -(2 * hubAsRatio y * (y + 2) ^ 2) / (y * gamma y) := by
        simp only [hgdef, am_eq]
        unfold gamma at *
        field_simp
        ring
      rw [this]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ 2 * hubAsRatio y * (y + 2) ^ 2 := by positivity
      linarith
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hR) hR
  simp only [intervalIntegral.integral_same, zero_add, am_eq, hub_one, wf_one] at this
  have hR0 : (0:ℝ) < R := by linarith
  have := hub_pos R hR0
  have := wf_pos R hR0
  have : 0 < R * hubAsRatio R := by positivity
  linarith
end FLHelp_trajprops
open FluidGreedyMatching.CliqueBomb FLHelp_trajprops in
theorem FluidGreedyMatching.CliqueBomb.fl_trajR_props :
    (∀ r : ℝ, 1 ≤ r → HasDerivAt trajR
      ((activeMass (trajR r) * ((r + 2) / (r * gamma r))) • limDrift true (trajR r)) r) ∧
    trajR 1 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧
    (∀ r : ℝ, 1 ≤ r → ∀ i, 0 ≤ trajR r i ∧ trajR r i ≤ 2) ∧
    AntitoneOn hubAsRatio (Set.Ici 1) ∧ (∀ r : ℝ, 1 ≤ r → 0 < hubAsRatio r) ∧
    (∀ R : ℝ, 1 ≤ R →
      ∫ x in (1 : ℝ)..R, activeMass (trajR x) * ((x + 2) / (x * gamma x)) ≤ 6) := by
  refine ⟨fun r hr => traj_deriv r (by linarith), ?_, bounds, hub_anti,
    fun r hr => hub_pos r (by linarith), integral_le_six⟩
  rw [trajR_eq, hub_one, wf_one, intervalIntegral.integral_same]
  norm_num
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
namespace FLHelp_trajectory
lemma trajR_zero (r : ℝ) : trajR r 0 = hubAsRatio r := by simp [trajR]
lemma trajR_one (r : ℝ) : trajR r 1 = hubAsRatio r := by simp [trajR]
lemma am_eq (z : Vec 8) : activeMass z = z 0 + z 1 + z 2 + z 3 + 2 * z 4 + z 5 + z 6 := rfl
lemma am_bounds (z : Vec 8) (h : ∀ i, 0 ≤ z i ∧ z i ≤ 2) :
    z 0 + z 1 ≤ activeMass z ∧ activeMass z ≤ 16 := by
  rw [am_eq]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2]
lemma ratio_bounds (R x : ℝ) (hx1 : 1 ≤ x) (hxR : x ≤ R) :
    1 / (R * gamma R) ≤ (x + 2) / (x * gamma x) ∧ (x + 2) / (x * gamma x) ≤ 1 := by
  have hxg : 0 < x * gamma x := by unfold gamma; positivity
  have hRg : 0 < R * gamma R := by
    unfold gamma; have : (0:ℝ) < R := by linarith
    positivity
  have hmono : x * gamma x ≤ R * gamma R := by
    have hx0 : (0:ℝ) ≤ x := by linarith
    have hR0 : (0:ℝ) ≤ R := by linarith
    unfold gamma
    nlinarith [mul_nonneg (sub_nonneg.2 hxR)
      (by positivity : (0:ℝ) ≤ R ^ 2 + R * x + x ^ 2 + 3 * R + 3 * x + 3)]
  constructor
  · rw [div_le_div_iff₀ hRg hxg]; nlinarith
  · rw [div_le_one hxg]; unfold gamma; nlinarith
lemma small_mul_lt (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : L * (ε / (L + 1)) < ε := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
end FLHelp_trajectory
open FLHelp_trajectory
theorem FluidGreedyMatching.CliqueBomb.fl_trajectory (R : ℝ) (hR : 1 < R) :
    ∃ (T K : ℝ) (ζ : ℝ → Vec 8), 0 < T ∧ T ≤ 6 ∧ 0 ≤ K ∧
      ζ 0 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧ ζ T = trajR R ∧
      (∀ τ ∈ Set.Icc 0 T, (∀ i, 0 ≤ ζ τ i ∧ ζ τ i ≤ 2) ∧
        hubAsRatio R ≤ ζ τ 0 ∧ hubAsRatio R ≤ ζ τ 1) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ τ' ∈ Set.Icc 0 T, ‖ζ τ - ζ τ'‖ ≤ K * |τ - τ'|) ∧
      (∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → τ + δ ≤ T →
        ‖ζ (τ + δ) - ζ τ - δ • limDrift true (ζ τ)‖ ≤ K * δ ^ 2) := by
  obtain ⟨hderiv, htraj1, hbd, hanti, hpos, h6⟩ := fl_trajR_props
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ,
      φ = fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x)) := ⟨_, rfl⟩
  have hd : ∀ r : ℝ, 1 ≤ r → HasDerivAt trajR (φ r • limDrift true (trajR r)) r := by
    intro r hr; rw [hφ]; exact hderiv r hr
  have hT6 : ∫ x in (1 : ℝ)..R, φ x ≤ 6 := by rw [hφ]; exact h6 R hR.le
  clear hderiv h6
  set e := hubAsRatio R with he_def
  have he : 0 < e := hpos R hR.le
  obtain ⟨L, hL0, hL⟩ := fl_limDrift_lipschitz true e he
  have hR1 : (1 : ℝ) ∈ Set.Icc 1 R := ⟨le_refl _, hR.le⟩
  have hRR : R ∈ Set.Icc 1 R := ⟨hR.le, le_refl _⟩
  have hhub : ∀ x ∈ Set.Icc 1 R, e ≤ hubAsRatio x := fun x hx =>
    hanti (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hR.le) hx.2
  have hbox : ∀ x ∈ Set.Icc 1 R, inBox e (trajR x) := by
    intro x hx
    refine ⟨fun i => ⟨(hbd x hx.1 i).1, by linarith [(hbd x hx.1 i).2]⟩, ?_, ?_⟩
    · rw [trajR_zero]; exact hhub x hx
    · rw [trajR_one]; exact hhub x hx
  have hFlip : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R,
      ‖limDrift true (trajR x) - limDrift true (trajR y)‖ ≤ L * ‖trajR x - trajR y‖ := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact hL _ _ (hbox x hx) (hbox y hy) i
  have hdiam : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, ‖trajR x - trajR y‖ ≤ 2 := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have := hbd x hx.1 i; have := hbd y hy.1 i
    constructor <;> linarith
  set BF := ‖limDrift true (trajR 1)‖ + 2 * L with hBF_def
  have hBF0 : 0 ≤ BF := by positivity
  have hBF : ∀ x ∈ Set.Icc 1 R, ‖limDrift true (trajR x)‖ ≤ BF := by
    intro x hx
    have h1 := hFlip x hx 1 hR1
    have h2 := hdiam x hx 1 hR1
    calc _ ≤ ‖limDrift true (trajR 1)‖ +
          ‖limDrift true (trajR x) - limDrift true (trajR 1)‖ := norm_le_insert' _ _
      _ ≤ _ := by nlinarith
  set c := 2 * e * (1 / (R * gamma R)) with hc_def
  have hRg : 0 < R * gamma R := by
    unfold gamma; have : (0:ℝ) < R := by linarith
    positivity
  have hc : 0 < c := by positivity
  have hφb : ∀ x ∈ Set.Icc 1 R, c ≤ φ x ∧ φ x ≤ 16 := by
    intro x hx
    obtain ⟨ham1, ham2⟩ := am_bounds (trajR x) (hbd x hx.1)
    obtain ⟨hr1, hr2⟩ := ratio_bounds R x hx.1 hx.2
    rw [trajR_zero, trajR_one] at ham1
    have hh := hhub x hx
    have hr0 : 0 ≤ 1 / (R * gamma R) := by positivity
    rw [hφ]
    constructor
    · exact mul_le_mul (by linarith) hr1 hr0 (by linarith)
    · have : 0 ≤ activeMass (trajR x) := by linarith
      calc activeMass (trajR x) * ((x + 2) / (x * gamma x))
          ≤ 16 * 1 := mul_le_mul ham2 hr2 (le_trans hr0 hr1) (by norm_num)
        _ = 16 := by norm_num
  have htc : ContinuousOn trajR (Set.Icc 1 R) := fun x hx =>
    (hd x hx.1).continuousAt.continuousWithinAt
  have hamc : ContinuousOn (fun x => activeMass (trajR x)) (Set.Icc 1 R) :=
    (LinearMap.continuous_of_finiteDimensional activeMass).comp_continuousOn htc
  have hrc : ContinuousOn (fun x : ℝ => (x + 2) / (x * gamma x)) (Set.Icc 1 R) := by
    apply ContinuousOn.div (by fun_prop) (by unfold gamma; fun_prop)
    intro x hx; unfold gamma; have := hx.1
    have : (0:ℝ) < x := by linarith
    positivity
  have hφc : ContinuousOn φ (Set.Icc 1 R) := by rw [hφ]; exact hamc.mul hrc
  have hFc : ContinuousOn (fun x => limDrift true (trajR x)) (Set.Icc 1 R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 htc x hx (ε / (L + 1)) (by positivity)
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    rw [dist_eq_norm]
    calc ‖_‖ ≤ L * ‖trajR y - trajR x‖ := hFlip y hy x hx
      _ ≤ L * (ε / (L + 1)) := by
          gcongr; rw [← dist_eq_norm]; exact (hδ' y hy hyx).le
      _ < ε := small_mul_lt L ε hL0 hε
  have hfc : ContinuousOn (fun x => φ x • limDrift true (trajR x)) (Set.Icc 1 R) :=
    hφc.smul hFc
  have hsub : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      Set.uIcc a b ⊆ Set.Icc 1 R := by
    intro a b ha hb hab; rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha.1 hb.2
  obtain ⟨τf, hτf⟩ : ∃ τf : ℝ → ℝ, τf = fun x => ∫ t in (1 : ℝ)..x, φ t := ⟨_, rfl⟩
  have hτ1 : τf 1 = 0 := by rw [hτf]; simp
  have hτdiff : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      τf b - τf a = ∫ t in a..b, φ t := by
    intro a b ha hb hab
    rw [hτf]
    apply intervalIntegral.integral_interval_sub_left
    · exact (hφc.mono (hsub 1 b hR1 hb hb.1)).intervalIntegrable
    · exact (hφc.mono (hsub 1 a hR1 ha ha.1)).intervalIntegrable
  have hτb : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      c * (b - a) ≤ τf b - τf a ∧ τf b - τf a ≤ 16 * (b - a) := by
    intro a b ha hb hab
    rw [hτdiff a b ha hb hab]
    have hint : IntervalIntegrable φ volume a b := (hφc.mono (hsub a b ha hb hab)).intervalIntegrable
    have hmem : ∀ x ∈ Set.Icc a b, x ∈ Set.Icc 1 R := fun x hx =>
      ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
    constructor
    · have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := c)) hint
        (fun x hx => (hφb x (hmem x hx)).1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
    · have := intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := (16:ℝ)))
        (fun x hx => (hφb x (hmem x hx)).2)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
  have hsep : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, c * |y - x| ≤ |τf y - τf x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have := (hτb x y hx hy hxy).1
      rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg (by nlinarith)]; exact this
    · have := (hτb y x hy hx hyx).1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx), abs_sub_comm,
        abs_of_nonneg (by nlinarith)]; exact this
  have hτc : ContinuousOn τf (Set.Icc 1 R) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 1) (b := R)
      (f := φ) (by rw [Set.uIcc_of_le hR.le]; exact hφc.integrableOn_compact isCompact_Icc)
    rw [Set.uIcc_of_le hR.le] at this
    rw [hτf]; exact this
  have htrajdiff : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      trajR b - trajR a = ∫ t in a..b, φ t • limDrift true (trajR t) := by
    intro a b ha hb hab
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact hd x (hsub a b ha hb hab hx).1
    · exact (hfc.mono (hsub a b ha hb hab)).intervalIntegrable
  have hmemIoc : ∀ a b x, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b → x ∈ Set.uIoc a b →
      x ∈ Set.Icc 1 R ∧ a ≤ x ∧ x ≤ b := by
    intro a b x ha hb hab hx
    rw [Set.uIoc_of_le hab] at hx
    exact ⟨⟨le_trans ha.1 hx.1.le, le_trans hx.2 hb.2⟩, hx.1.le, hx.2⟩
  have hlip0 : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      ‖trajR b - trajR a‖ ≤ 16 * BF * (b - a) := by
    intro a b ha hb hab
    rw [htrajdiff a b ha hb hab]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 16 * BF)
      (f := fun t => φ t • limDrift true (trajR t)) (by
        intro x hx
        obtain ⟨hx1, -, -⟩ := hmemIoc a b x ha hb hab hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hφb x hx1).1])]
        exact mul_le_mul (hφb x hx1).2 (hBF x hx1) (norm_nonneg _) (by norm_num))
    rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this
  have hlip : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, ‖trajR y - trajR x‖ ≤ 16 * BF * |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact hlip0 x y hx hy hxy
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx)]; exact hlip0 y x hy hx hyx
  have hcons : ∀ a b, a ∈ Set.Icc 1 R → b ∈ Set.Icc 1 R → a ≤ b →
      ‖trajR b - trajR a - (τf b - τf a) • limDrift true (trajR a)‖ ≤
        16 * L * (16 * BF) * (b - a) ^ 2 := by
    intro a b ha hb hab
    have hint1 : IntervalIntegrable (fun t => φ t • limDrift true (trajR t)) volume a b :=
      (hfc.mono (hsub a b ha hb hab)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => φ t • limDrift true (trajR a)) volume a b :=
      ((hφc.smul continuousOn_const).mono (hsub a b ha hb hab)).intervalIntegrable
    have heq : trajR b - trajR a - (τf b - τf a) • limDrift true (trajR a) =
        ∫ t in a..b, (φ t • limDrift true (trajR t) - φ t • limDrift true (trajR a)) := by
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_smul_const,
        htrajdiff a b ha hb hab, hτdiff a b ha hb hab]
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 16 * L * (16 * BF) * (b - a))
      (f := fun t => φ t • limDrift true (trajR t) - φ t • limDrift true (trajR a)) (by
        intro x hx
        obtain ⟨hx1, hax, hxb⟩ := hmemIoc a b x ha hb hab hx
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hφb x hx1).1])]
        have h1 := hFlip x hx1 a ha
        have h2 := hlip a ha x hx1
        rw [abs_of_nonneg (sub_nonneg.2 hax)] at h2
        have h3 : ‖limDrift true (trajR x) - limDrift true (trajR a)‖ ≤ L * (16 * BF * (b - a)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (by nlinarith)) hL0)
        calc φ x * ‖limDrift true (trajR x) - limDrift true (trajR a)‖
            ≤ 16 * (L * (16 * BF * (b - a))) :=
              mul_le_mul (hφb x hx1).2 h3 (norm_nonneg _) (by norm_num)
          _ = 16 * L * (16 * BF) * (b - a) := by ring)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at this
    calc _ ≤ 16 * L * (16 * BF) * (b - a) * (b - a) := this
      _ = _ := by ring
  set T := τf R with hT_def
  have hTpos : 0 < T := by
    have := (hτb 1 R hR1 hRR hR.le).1
    rw [hτ1] at this; nlinarith
  have hTle : T ≤ 6 := by rw [hT_def, hτf]; exact hT6
  set ρ : ℝ → ℝ := fun t => Classical.epsilon (fun r => r ∈ Set.Icc 1 R ∧ τf r = t) with hρ_def
  have hρ : ∀ t ∈ Set.Icc 0 T, ρ t ∈ Set.Icc 1 R ∧ τf (ρ t) = t := by
    intro t ht
    have hex : ∃ r, r ∈ Set.Icc 1 R ∧ τf r = t := by
      have := intermediate_value_Icc hR.le hτc (by rw [hτ1]; exact ht)
      obtain ⟨r, hr, hrt⟩ := this
      exact ⟨r, hr, hrt⟩
    exact Classical.epsilon_spec hex
  have huniq : ∀ x ∈ Set.Icc 1 R, ∀ y ∈ Set.Icc 1 R, τf x = τf y → x = y := by
    intro x hx y hy hxy
    have := hsep x hx y hy
    rw [hxy, sub_self, abs_zero] at this
    have h0 : |y - x| = 0 := le_antisymm (by
      by_contra hcon; push Not at hcon; nlinarith) (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h0; exact h0.symm
  have hρ0 : ρ 0 = 1 := by
    have h := hρ 0 ⟨le_refl _, hTpos.le⟩
    exact huniq _ h.1 1 hR1 (by rw [h.2, hτ1])
  have hρT : ρ T = R := by
    have h := hρ T ⟨hTpos.le, le_refl _⟩
    exact huniq _ h.1 R hRR (by rw [h.2])
  have hρmono : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, t ≤ t' → ρ t ≤ ρ t' := by
    intro t ht t' ht' htt
    by_contra hcon; push Not at hcon
    have := (hτb (ρ t') (ρ t) (hρ t' ht').1 (hρ t ht).1 hcon.le).1
    rw [(hρ t ht).2, (hρ t' ht').2] at this
    nlinarith
  set K := max (16 * BF / c) (16 * L * (16 * BF) / c ^ 2) with hK_def
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨T, K, fun t => trajR (ρ t), hTpos, hTle, hK0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hρ0, htraj1]
  · simp only [hρT]
  · intro t ht
    have hr := (hρ t ht).1
    refine ⟨hbd (ρ t) hr.1, ?_, ?_⟩
    · show e ≤ trajR (ρ t) 0
      rw [trajR_zero]; exact hhub _ hr
    · show e ≤ trajR (ρ t) 1
      rw [trajR_one]; exact hhub _ hr
  · intro t ht t' ht'
    have h1 := hlip (ρ t') (hρ t' ht').1 (ρ t) (hρ t ht).1
    have h2 := hsep (ρ t') (hρ t' ht').1 (ρ t) (hρ t ht).1
    rw [(hρ t ht).2, (hρ t' ht').2] at h2
    have h3 : |ρ t - ρ t'| ≤ |t - t'| / c := by rw [le_div_iff₀ hc]; linarith
    calc ‖trajR (ρ t) - trajR (ρ t')‖ ≤ 16 * BF * |ρ t - ρ t'| := h1
      _ ≤ 16 * BF * (|t - t'| / c) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * BF / c * |t - t'| := by ring
      _ ≤ K * |t - t'| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro t δ ht hδ htδ
    have hmt : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
    have hmtδ : t + δ ∈ Set.Icc 0 T := ⟨by linarith, htδ⟩
    have hab := hρmono t hmt (t + δ) hmtδ (by linarith)
    have hc1 := hcons (ρ t) (ρ (t + δ)) (hρ t hmt).1 (hρ (t + δ) hmtδ).1 hab
    rw [(hρ t hmt).2, (hρ (t + δ) hmtδ).2, add_sub_cancel_left] at hc1
    have hsp := (hτb (ρ t) (ρ (t + δ)) (hρ t hmt).1 (hρ (t + δ) hmtδ).1 hab).1
    rw [(hρ t hmt).2, (hρ (t + δ) hmtδ).2, add_sub_cancel_left] at hsp
    have hd0 : 0 ≤ ρ (t + δ) - ρ t := sub_nonneg.2 hab
    have hsq : (ρ (t + δ) - ρ t) ^ 2 ≤ δ ^ 2 / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : c * (ρ (t + δ) - ρ t) ≤ δ := hsp
      nlinarith [mul_nonneg hc.le hd0]
    calc ‖trajR (ρ (t + δ)) - trajR (ρ t) - δ • limDrift true (trajR (ρ t))‖
        ≤ 16 * L * (16 * BF) * (ρ (t + δ) - ρ t) ^ 2 := hc1
      _ ≤ 16 * L * (16 * BF) * (δ ^ 2 / c ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 16 * L * (16 * BF) / c ^ 2 * δ ^ 2 := by ring
      _ ≤ K * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
namespace FLHelp_limits
lemma gamma_pos (r : ℝ) (hr : 0 ≤ r) : 0 < gamma r := by
  unfold gamma; positivity
lemma theta_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ theta r := by
  unfold theta
  rw [Real.arctan_nonneg]
  positivity
lemma theta_lt (r : ℝ) : theta r < Real.pi / 2 := Real.arctan_lt_pi_div_two _
lemma exp_le (r : ℝ) (_hr : 0 ≤ r) :
    Real.exp ((theta r - theta 1) / Real.sqrt 3) ≤ Real.exp 2 := by
  apply Real.exp_le_exp.mpr
  have h1 := theta_lt r
  have h2 := theta_nonneg 1 (by norm_num)
  have hs : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpi := Real.pi_lt_four
  rw [div_le_iff₀ (by linarith)]
  nlinarith
lemma hub_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ hubAsRatio r := by
  unfold hubAsRatio; positivity
lemma hub_le (r : ℝ) (hr : 1 ≤ r) : hubAsRatio r ≤ Real.exp 2 / r := by
  unfold hubAsRatio
  have hr0 : 0 < r := by linarith
  have hs : Real.sqrt (gamma r / 7) ≤ r := by
    rw [Real.sqrt_le_left (by linarith)]
    unfold gamma
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have he := exp_le r hr0.le
  have hsn : 0 ≤ Real.sqrt (gamma r / 7) := Real.sqrt_nonneg _
  have hen : 0 ≤ Real.exp ((theta r - theta 1) / Real.sqrt 3) := (Real.exp_pos _).le
  calc r⁻¹ ^ 2 * Real.sqrt (gamma r / 7) * Real.exp ((theta r - theta 1) / Real.sqrt 3)
      ≤ r⁻¹ ^ 2 * r * Real.exp 2 := by
        apply mul_le_mul _ he hen (by positivity)
        exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = Real.exp 2 / r := by field_simp
lemma frac_le (r : ℝ) (hr : 1 ≤ r) : 2 * (r + 2) ^ 2 / (r * gamma r) ≤ 4 / r := by
  have hr0 : 0 < r := by linarith
  have hg := gamma_pos r hr0.le
  rw [div_le_div_iff₀ (by positivity) hr0]
  unfold gamma
  nlinarith
lemma integrand_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ exactIntegrand r := by
  unfold exactIntegrand
  have := hub_nonneg r hr
  have := gamma_pos r hr.le
  positivity
lemma integrand_le (r : ℝ) (hr : 1 ≤ r) : exactIntegrand r ≤ 4 * Real.exp 2 * r ^ (-2 : ℝ) := by
  unfold exactIntegrand
  have hr0 : 0 < r := by linarith
  have h1 := hub_le r hr
  have h2 := frac_le r hr
  have hn := hub_nonneg r hr0
  have hg := gamma_pos r hr0.le
  have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr0.le]; norm_cast
  rw [hrpow]
  calc hubAsRatio r * (2 * (r + 2) ^ 2 / (r * gamma r)) ≤ (Real.exp 2 / r) * (4 / r) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 * Real.exp 2 * (r ^ 2)⁻¹ := by field_simp
lemma integrand_cont : ContinuousOn exactIntegrand (Set.Ioi 0) := by
  intro r hr
  have hr0 : 0 < r := hr
  apply ContinuousAt.continuousWithinAt
  have hg := gamma_pos r hr0.le
  unfold exactIntegrand hubAsRatio theta gamma
  unfold gamma at hg
  have : r * (r ^ 2 + 3 * r + 3) ≠ 0 := by positivity
  fun_prop (disch := first | assumption | positivity)
lemma integrable : IntegrableOn exactIntegrand (Set.Ioi (1 : ℝ)) volume := by
  have hI : IntegrableOn (fun t : ℝ => 4 * Real.exp 2 * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  refine hI.mono' ?_ ?_
  · exact (integrand_cont.mono (fun x (hx : (1:ℝ) < x) => (show (0:ℝ) < x by
      exact lt_trans one_pos hx))).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg x (by linarith))]
    exact integrand_le x hx1.le
lemma hub_tendsto : Tendsto hubAsRatio atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => Real.exp 2 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr using hub_nonneg r hr
  · filter_upwards [eventually_ge_atTop 1] with r hr using hub_le r hr
lemma q_tendsto : Tendsto (fun R : ℝ => R * hubAsRatio R) atTop (𝓝 terminalSatellite) := by
  have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hA : Tendsto (fun R : ℝ => Real.sqrt ((1 + 3 * R⁻¹ + 3 * R⁻¹ ^ 2) / 7)) atTop
      (𝓝 (Real.sqrt ((1 + 3 * 0 + 3 * 0 ^ 2) / 7))) := by
    apply Tendsto.sqrt
    apply Tendsto.div_const
    exact ((tendsto_const_nhds.add (hinv.const_mul 3)).add ((hinv.pow 2).const_mul 3))
  have harg : Tendsto (fun R : ℝ => (2 * R + 3) / Real.sqrt 3) atTop atTop := by
    apply Tendsto.atTop_div_const (Real.sqrt_pos.mpr (by norm_num))
    apply tendsto_atTop_add_const_right
    exact tendsto_id.const_mul_atTop (by norm_num)
  have hth : Tendsto theta atTop (𝓝 (Real.pi / 2)) := by
    unfold theta
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hB : Tendsto (fun R => Real.exp ((theta R - theta 1) / Real.sqrt 3)) atTop
      (𝓝 (Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3))) := by
    apply Tendsto.rexp
    apply Tendsto.div_const
    exact hth.sub tendsto_const_nhds
  have hlim := hA.mul hB
  have hval : Real.sqrt ((1 + 3 * 0 + 3 * 0 ^ 2) / 7) *
      Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) = terminalSatellite := by
    unfold terminalSatellite
    rw [show ((1:ℝ) + 3 * 0 + 3 * 0 ^ 2) / 7 = (7 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  unfold hubAsRatio
  have hgeq : (1 + 3 * R⁻¹ + 3 * R⁻¹ ^ 2) / 7 = (gamma R / 7) / R ^ 2 := by
    unfold gamma; field_simp
  rw [hgeq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le]
  field_simp
end FLHelp_limits
open FLHelp_limits
theorem FluidGreedyMatching.CliqueBomb.fl_limits :
    IntegrableOn exactIntegrand (Set.Ici (1 : ℝ)) volume ∧
    Tendsto hubAsRatio atTop (𝓝 0) ∧
    Tendsto (fun R => trajR R 7 + trajR R 4) atTop (𝓝 (3 * rho)) := by
  refine ⟨?_, hub_tendsto, ?_⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrable
  · have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) 1 integrable
      tendsto_id
    have h2 := (q_tendsto.pow 2)
    have h := h1.add h2
    have hrho : 3 * rho = (∫ x in Set.Ioi (1 : ℝ), exactIntegrand x) + terminalSatellite ^ 2 := by
      unfold rho
      rw [integral_Ici_eq_integral_Ioi]
      ring
    rw [hrho]
    refine h.congr' (Eventually.of_forall fun R => ?_)
    simp [trajR]
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_matching
open FluidGreedyMatching.CliqueBomb
section generic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def endp (p : Sym2 V × Bool) : V :=
  if p.2 then (Quot.out p.1).1 else (Quot.out p.1).2
theorem mk_out (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := by
  exact Quot.out_eq e
theorem out_fst_mem (e : Sym2 V) : (Quot.out e).1 ∈ e := by
  have h := mk_out e
  have : (Quot.out e).1 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_left _ _
  rwa [h] at this
theorem out_snd_mem (e : Sym2 V) : (Quot.out e).2 ∈ e := by
  have h := mk_out e
  have : (Quot.out e).2 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_right _ _
  rwa [h] at this
theorem endp_mem (p : Sym2 V × Bool) : endp p ∈ p.1 := by
  unfold endp
  split_ifs
  · exact out_fst_mem _
  · exact out_snd_mem _
theorem edge_unique {M : G.Subgraph} (hM : M.IsMatching) {v : V} {e e' : Sym2 V}
    (he : e ∈ M.edgeSet) (he' : e' ∈ M.edgeSet) (hv : v ∈ e) (hv' : v ∈ e') : e = e' := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hv'
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he he'
  rw [hM.eq_of_adj_left he he']
theorem endp_injOn {M : G.Subgraph} (hM : M.IsMatching) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ M.edgeSet) :
    Set.InjOn endp ((E ×ˢ (Finset.univ : Finset Bool) : Finset (Sym2 V × Bool)) : Set (Sym2 V × Bool)) := by
  rintro ⟨e, b⟩ hp ⟨e', b'⟩ hp' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
    Set.mem_univ, and_true, Finset.mem_product, Finset.mem_univ] at hp hp'
  have h1 := endp_mem (e, b)
  have h2 := endp_mem (e', b')
  rw [heq] at h1
  have hee : e = e' := edge_unique hM (hE e hp) (hE e' hp') h1 h2
  subst hee
  refine Prod.ext rfl ?_
  simp only
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset (hE e hp))
  have hne : (Quot.out e).1 ≠ (Quot.out e).2 := by
    intro h; apply hnd; rw [← mk_out e, h]; exact Sym2.mk_isDiag_iff.mpr rfl
  unfold endp at heq
  cases b <;> cases b' <;> simp_all
theorem two_mul_ncard_le {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ Fintype.card V := by
  classical
  set E := (Set.toFinite M.edgeSet).toFinset with hEdef
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => by simpa [hEdef] using he
  have hc : M.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card _ _
  have hinj := endp_injOn hM E hE
  have := Finset.card_le_card_of_injOn endp (s := E ×ˢ (Finset.univ : Finset Bool))
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_univ] at this
  omega
theorem two_mul_ncard_eq {M : G.Subgraph} (hM : M.IsMatching) (hs : ∀ v, v ∈ M.verts) :
    2 * M.edgeSet.ncard = Fintype.card V := by
  classical
  refine le_antisymm (two_mul_ncard_le hM) ?_
  set E := (Set.toFinite M.edgeSet).toFinset with hEdef
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => by simpa [hEdef] using he
  have hc : M.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card _ _
  have hinj := endp_injOn hM E hE
  have himg : (E ×ˢ (Finset.univ : Finset Bool)).image endp = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨w, hw, -⟩ := hM (hs v)
    have hmem : s(v, w) ∈ E := by simpa [hEdef] using hw
    have hv : v ∈ s(v, w) := Sym2.mem_mk_left _ _
    rw [← mk_out (s(v, w))] at hv
    rw [Finset.mem_image]
    rcases Sym2.mem_iff.mp hv with h | h
    · exact ⟨(s(v, w), true), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩,
        by unfold endp; simp only [ite_true]; exact h.symm⟩
    · exact ⟨(s(v, w), false), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩,
        by unfold endp; simp only [Bool.false_eq_true, ite_false]; exact h.symm⟩
  have := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_product] at this
  simp only [Finset.card_univ, Fintype.card_bool] at this
  omega
end generic
section bomb
variable {n m : ℕ}
def pr : BombVertex n m → BombVertex n m
  | .inl (c, i) =>
      if c = 0 then .inl (2, i) else if c = 1 then .inl (3, i)
      else if c = 2 then .inl (0, i) else .inl (1, i)
  | .inr (c, j) => if c = 0 then .inr (1, j) else .inr (0, j)
theorem pr_pr (v : BombVertex n m) : pr (pr v) = v := by
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr]
  · fin_cases c <;> simp [pr]
theorem pr_ne (v : BombVertex n m) : pr v ≠ v := by
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr]
  · fin_cases c <;> simp [pr]
theorem adj_pr (σ : ℝ) (κ : Bool) (v : BombVertex n (satellites σ n)) :
    (doubleBomb σ κ n).Adj v (pr v) := by
  refine ⟨(pr_ne v).symm, ?_⟩
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr, bombEdge]
  · fin_cases c <;> simp [pr, bombEdge]
def prGraph : SimpleGraph (BombVertex n m) where
  Adj v w := w = pr v
  symm := ⟨fun v w h => by
    show v = pr w
    have h' : w = pr v := h
    rw [h', pr_pr]⟩
  loopless := ⟨fun v h => pr_ne v h.symm⟩
end bomb
end FLHelp_matching
open FluidGreedyMatching.CliqueBomb FLHelp_matching
theorem FluidGreedyMatching.CliqueBomb.fl_matching_number (σ : ℝ) (κ : Bool) (n : ℕ) :
    matchingNumber (doubleBomb σ κ n) = 2 * n + satellites σ n := by
  classical
  have hcard : Fintype.card (BombVertex n (satellites σ n)) = 4 * n + 2 * satellites σ n := by
    simp only [BombVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hle : (prGraph : SimpleGraph (BombVertex n (satellites σ n))) ≤ doubleBomb σ κ n := by
    intro v w h
    have h' : w = pr v := h
    subst h'
    exact adj_pr σ κ v
  set M := SimpleGraph.toSubgraph _ hle with hMdef
  have hMm : M.IsMatching := by
    intro v _
    refine ⟨pr v, rfl, fun w hw => hw⟩
  have hMs : ∀ v, v ∈ M.verts := fun v => Set.mem_univ v
  have hMe := two_mul_ncard_eq hMm hMs
  unfold matchingNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro M' hM'
    have := two_mul_ncard_le (Finset.mem_filter.mp hM').2
    omega
  · have h1 : M ∈ Finset.univ.filter (fun M : (doubleBomb σ κ n).Subgraph => M.IsMatching) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMm⟩
    have := Finset.le_sup (f := fun M : (doubleBomb σ κ n).Subgraph => M.edgeSet.ncard) h1
    omega
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_approx
open FluidGreedyMatching.CliqueBomb
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
def rl (e : V ≃ W) (S : RunState V) : RunState W :=
  (S.1.map e.toEmbedding, S.2.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩)
lemma unif_map (e : V ≃ W) (s : Finset V) (h : s.Nonempty)
    (h' : (s.map e.toEmbedding).Nonempty) :
    PMF.uniformOfFinset (s.map e.toEmbedding) h' = (PMF.uniformOfFinset s h).map e := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFinset_apply, Finset.mem_map_equiv]
  · intro a ha
    have : b ≠ e a := by intro hb; apply ha; simp [hb]
    simp [this]
lemma activeNeighbors_map {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) (U : Finset V) (v : V) :
    activeNeighbors H (U.map e.toEmbedding) (e v) =
      (activeNeighbors G U v).map e.toEmbedding := by
  ext w
  obtain ⟨x, rfl⟩ := e.surjective w
  have hx : e x = e.toEmbedding x := rfl
  rw [hx]
  simp only [activeNeighbors, Finset.mem_filter, Finset.mem_map']
  rw [← hx, hadj]
lemma step_map' {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) (S : RunState V) :
    stepLaw H none (rl e S) = (stepLaw G none S).map (rl e) := by
  unfold stepLaw
  simp only [rl]
  by_cases hU : S.1.Nonempty
  · have hU' : (S.1.map e.toEmbedding).Nonempty := hU.map
    simp only [hU', hU, ↓reduceDIte]
    rw [unif_map e S.1 hU hU', PMF.bind_map, PMF.map_bind]
    congr 1
    funext v
    simp only [Function.comp, activeNeighbors_map e hadj S.1 v]
    by_cases hN : (activeNeighbors G S.1 v).Nonempty
    · have hN' : ((activeNeighbors G S.1 v).map e.toEmbedding).Nonempty := hN.map
      simp only [hN', hN, ↓reduceDIte]
      rw [unif_map e _ hN hN', PMF.map_comp, PMF.map_comp]
      congr 1
      funext w
      simp only [Function.comp]
      have h1 : e v = e.toEmbedding v := rfl
      have h2 : e w = e.toEmbedding w := rfl
      rw [h1, h2, ← Finset.map_erase, ← Finset.map_erase]
      simp only [rl, Finset.map_insert]
      rfl
    · have hN' : ¬ ((activeNeighbors G S.1 v).map e.toEmbedding).Nonempty := by
        simpa using hN
      simp only [hN', hN, ↓reduceDIte, PMF.pure_map]
      have h1 : e v = e.toEmbedding v := rfl
      rw [h1, ← Finset.map_erase]
      rfl
  · have hU' : ¬ (S.1.map e.toEmbedding).Nonempty := by simpa using hU
    simp only [hU', hU, ↓reduceDIte, PMF.pure_map]
    rfl
lemma step_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : RunState V) :
    stepLaw H none (rl φ.toEquiv S) = (stepLaw G none S).map (rl φ.toEquiv) :=
  step_map' φ.toEquiv (fun _ _ => φ.map_adj_iff) S
lemma runLaw_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (t : ℕ) :
    runLaw H none t = (runLaw G none t).map (rl φ.toEquiv) := by
  induction t with
  | zero =>
    simp only [runLaw, PMF.pure_map]
    congr 1
    simp [rl]
  | succ t ih =>
    simp only [runLaw]
    rw [ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext S
    exact step_map φ S
lemma expectedSize_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    expectedSize H = expectedSize G := by
  rw [expectedSize_eq_pexp, expectedSize_eq_pexp, Fintype.card_congr φ.toEquiv,
    runLaw_map φ, pexp_map]
  simp [rl]
lemma matchingNumber_le_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber G ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  apply Finset.sup_le
  intro M hM
  rw [Finset.mem_filter] at hM
  have hm : (M.map φ.toHom).IsMatching := hM.2.map φ.toHom φ.injective
  have hcard : M.edgeSet.ncard = (M.map φ.toHom).edgeSet.ncard := by
    rw [SimpleGraph.Subgraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Sym2.map.injective (f := ⇑φ.toHom) φ.injective)]
  rw [hcard]
  exact Finset.le_sup (f := fun M : H.Subgraph => M.edgeSet.ncard)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
lemma matchingNumber_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber H = matchingNumber G :=
  le_antisymm (matchingNumber_le_iso φ.symm) (matchingNumber_le_iso φ)
lemma expectedRatio_nonneg (G : SimpleGraph V) : 0 ≤ expectedRatio G := by
  unfold expectedRatio expectedSize
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun M _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
end FLHelp_approx
open FluidGreedyMatching.CliqueBomb FLHelp_approx
theorem FluidGreedyMatching.CliqueBomb.fl_approx_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : 0 < matchingNumber G) : approximationRatio ≤ expectedRatio G := by
  let e := Fintype.equivFin V
  let φ : G ≃g G.map e := SimpleGraph.Iso.map e G
  have h1 : expectedRatio (G.map e) = expectedRatio G := by
    unfold expectedRatio
    rw [expectedSize_iso φ, matchingNumber_iso φ]
  have h2 : 0 < matchingNumber (G.map e) := by rw [matchingNumber_iso φ]; exact hG
  unfold approximationRatio
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨N, G', _, rfl⟩
    exact expectedRatio_nonneg G'
  · exact ⟨Fintype.card V, G.map e, h2, h1.symm⟩
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace FLHelp_rho
open FluidGreedyMatching.CliqueBomb Real
lemma arctan_le_poly (y : ℝ) (hy : 0 ≤ y) : Real.arctan y ≤ y - y ^ 3 / 3 + y ^ 5 / 5 := by
  let g : ℝ → ℝ := fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y
  have hd : ∀ y, HasDerivAt g (y ^ 6 / (1 + y ^ 2)) y := by
    intro y
    have := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
      ((hasDerivAt_pow 5 y).div_const 5)).sub (Real.hasDerivAt_arctan y)
    refine this.congr_deriv ?_
    have : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hy
  simp only [g] at this
  simp at this
  linarith
lemma poly_le_arctan (y : ℝ) (hy : 0 ≤ y) :
    y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 ≤ Real.arctan y := by
  let g : ℝ → ℝ := fun y => Real.arctan y - (y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7)
  have hd : ∀ y, HasDerivAt g (y ^ 8 / (1 + y ^ 2)) y := by
    intro y
    have := (Real.hasDerivAt_arctan y).sub ((((hasDerivAt_id' y).sub
      ((hasDerivAt_pow 3 y).div_const 3)).add ((hasDerivAt_pow 5 y).div_const 5)).sub
      ((hasDerivAt_pow 7 y).div_const 7))
    refine this.congr_deriv ?_
    have : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hy
  simp only [g] at this
  simp at this
  linarith
lemma psi1_bounds :
    (1 : ℝ) / 5 - 1 / 125 + 9 / 15625 - 27 / 546875 ≤ (Real.pi / 2 - theta 1) / Real.sqrt 3 ∧
    (Real.pi / 2 - theta 1) / Real.sqrt 3 ≤ (1 : ℝ) / 5 - 1 / 125 + 9 / 15625 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hθ : Real.pi / 2 - theta 1 = Real.arctan (Real.sqrt 3 / 5) := by
    unfold theta
    have : Real.sqrt 3 / 5 = ((2 * 1 + 3) / Real.sqrt 3)⁻¹ := by
      field_simp; norm_num
    rw [this, Real.arctan_inv_of_pos (by positivity)]
  rw [hθ]
  set y := Real.sqrt 3 / 5 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = 3 / 25 := by rw [hy]; field_simp; rw [h3s]; norm_num
  have hyd : y / Real.sqrt 3 = 1 / 5 := by rw [hy]; field_simp
  have e1 : y - y ^ 3 / 3 + y ^ 5 / 5 = y * (1 - y ^ 2 / 3 + (y ^ 2) ^ 2 / 5) := by ring
  have e2 : y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 =
      y * (1 - y ^ 2 / 3 + (y ^ 2) ^ 2 / 5 - (y ^ 2) ^ 3 / 7) := by ring
  have u := arctan_le_poly y hy0
  have l := poly_le_arctan y hy0
  rw [e1, hy2] at u
  rw [e2, hy2] at l
  constructor
  · rw [le_div_iff₀ h3]
    have : y = Real.sqrt 3 / 5 := hy
    rw [this] at l
    nlinarith
  · rw [div_le_iff₀ h3]
    have : y = Real.sqrt 3 / 5 := hy
    rw [this] at u
    nlinarith
lemma sqrt7_bounds : (26457513 : ℝ) / 10 ^ 7 ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ 26457514 / 10 ^ 7 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num
lemma x_bounds :
    (45820777 : ℝ) / 10 ^ 8 ≤ terminalSatellite ∧ terminalSatellite ≤ 45823242 / 10 ^ 8 := by
  obtain ⟨pl, pu⟩ := psi1_bounds
  obtain ⟨sl, su⟩ := sqrt7_bounds
  set ψ := (Real.pi / 2 - theta 1) / Real.sqrt 3 with hψ
  have ht : terminalSatellite = Real.exp ψ / Real.sqrt 7 := by
    unfold terminalSatellite; rw [hψ]; ring
  set a : ℝ := 1 / 5 - 1 / 125 + 9 / 15625 - 27 / 546875 with ha
  set b : ℝ := 1 / 5 - 1 / 125 + 9 / 15625 with hb
  have hea : |Real.exp a - ∑ m ∈ Finset.range 5, a ^ m / m.factorial| ≤
      |a| ^ 5 * ((Nat.succ 5 : ℝ) / (Nat.factorial 5 * 5)) :=
    Real.exp_bound (by rw [ha]; norm_num [abs_of_pos]) (by norm_num)
  have heb : |Real.exp b - ∑ m ∈ Finset.range 5, b ^ m / m.factorial| ≤
      |b| ^ 5 * ((Nat.succ 5 : ℝ) / (Nat.factorial 5 * 5)) :=
    Real.exp_bound (by rw [hb]; norm_num [abs_of_pos]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hea heb
  rw [ha] at hea; rw [hb] at heb
  norm_num [abs_of_pos] at hea heb
  have hlo := (abs_le.1 hea).1
  have hhi := (abs_le.1 heb).2
  have e1 : Real.exp a ≤ Real.exp ψ := Real.exp_le_exp.2 pl
  have e2 : Real.exp ψ ≤ Real.exp b := Real.exp_le_exp.2 pu
  rw [ha] at e1; rw [hb] at e2
  have h7 : 0 < Real.sqrt 7 := by positivity
  rw [ht]
  constructor
  · rw [le_div_iff₀ h7]; nlinarith
  · rw [div_le_iff₀ h7]; nlinarith
noncomputable def Ef (r : ℝ) : ℝ := Real.exp ((theta r - theta 1) / Real.sqrt 3)
noncomputable def Ap (r : ℝ) : ℝ :=
  9911 / 20000 * r ^ 7 + 25223 / 50000 * r ^ 6 + 5021 / 20000 * r ^ 5 - 28541 / 100000 * r ^ 4
    + 5971 / 25000 * r ^ 3 - 3443 / 25000 * r ^ 2 + 603 / 12500 * r - 153 / 20000
noncomputable def Ad (r : ℝ) : ℝ :=
  7 * (9911 / 20000) * r ^ 6 + 6 * (25223 / 50000) * r ^ 5 + 5 * (5021 / 20000) * r ^ 4
    - 4 * (28541 / 100000) * r ^ 3 + 3 * (5971 / 25000) * r ^ 2 - 2 * (3443 / 25000) * r
    + 603 / 12500
noncomputable def Ph (t : ℝ) : ℝ :=
  9911 / 20000 + 25223 / 50000 * t + 5021 / 20000 * t ^ 2 - 28541 / 100000 * t ^ 3
    + 5971 / 25000 * t ^ 4 - 3443 / 25000 * t ^ 5 + 603 / 12500 * t ^ 6 - 153 / 20000 * t ^ 7
noncomputable def Np (r : ℝ) : ℝ := -(r * (r + 2) * Ap r + gamma r * (r * Ad r - 8 * Ap r))
noncomputable def Wf (r : ℝ) : ℝ :=
  -(2 / Real.sqrt 7) * Ef r * Real.sqrt (gamma r) * Ap r / r ^ 8
noncomputable def Wd (r : ℝ) : ℝ :=
  2 / Real.sqrt 7 * Ef r * Np r / (Real.sqrt (gamma r) * r ^ 9)
lemma gamma_pos (r : ℝ) : 0 < gamma r := by unfold gamma; nlinarith [sq_nonneg (r + 3 / 2)]
lemma hasDerivAt_gamma (r : ℝ) : HasDerivAt gamma (2 * r + 3) r := by
  have := ((hasDerivAt_pow 2 r).add ((hasDerivAt_id' r).const_mul 3)).add_const 3
  refine this.congr_deriv ?_
  simp
lemma hasDerivAt_theta (r : ℝ) : HasDerivAt theta (Real.sqrt 3 / (2 * gamma r)) r := by
  have h := ((((hasDerivAt_id' r).const_mul 2).add_const 3).div_const (Real.sqrt 3)).arctan
  refine h.congr_deriv ?_
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hg := gamma_pos r
  have e1 : ((2 * r + 3) / Real.sqrt 3) ^ 2 = (2 * r + 3) ^ 2 / 3 := by rw [div_pow, h3s]
  have e2 : 2 * 1 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
    field_simp; rw [h3s]
  rw [e1, e2]
  unfold gamma at hg ⊢
  have hg' : 3 + (2 * r + 3) ^ 2 ≠ 0 := by positivity
  have hg2 : r ^ 2 + 3 * r + 3 ≠ 0 := hg.ne'
  have e3 : (1 : ℝ) + (2 * r + 3) ^ 2 / 3 = 4 * (r ^ 2 + 3 * r + 3) / 3 := by ring
  rw [e3, one_div_div]
  field_simp
  ring
lemma hasDerivAt_Ef (r : ℝ) : HasDerivAt Ef (Ef r / (2 * gamma r)) r := by
  have h := (((hasDerivAt_theta r).sub_const (theta 1)).div_const (Real.sqrt 3)).exp
  refine h.congr_deriv ?_
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hg := (gamma_pos r).ne'
  unfold Ef
  field_simp
lemma hasDerivAt_Ap (r : ℝ) : HasDerivAt Ap (Ad r) r := by
  unfold Ap Ad
  have := ((((((((hasDerivAt_pow 7 r).const_mul (9911 / 20000 : ℝ)).add
    ((hasDerivAt_pow 6 r).const_mul (25223 / 50000 : ℝ))).add
    ((hasDerivAt_pow 5 r).const_mul (5021 / 20000 : ℝ))).sub
    ((hasDerivAt_pow 4 r).const_mul (28541 / 100000 : ℝ))).add
    ((hasDerivAt_pow 3 r).const_mul (5971 / 25000 : ℝ))).sub
    ((hasDerivAt_pow 2 r).const_mul (3443 / 25000 : ℝ))).add
    ((hasDerivAt_id' r).const_mul (603 / 12500 : ℝ))).sub_const (153 / 20000 : ℝ)
  refine this.congr_deriv ?_
  simp; ring
lemma hasDerivAt_Wf (r : ℝ) (hr : 0 < r) : HasDerivAt Wf (Wd r) r := by
  have hg := gamma_pos r
  have hs := ((hasDerivAt_gamma r).sqrt hg.ne')
  have h := (((((hasDerivAt_Ef r).const_mul (-(2 / Real.sqrt 7))).mul hs).mul
    (hasDerivAt_Ap r)).div (hasDerivAt_pow 8 r) (pow_ne_zero 8 hr.ne'))
  refine h.congr_deriv ?_
  unfold Wd Np
  set s := Real.sqrt (gamma r) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hg
  have hss : gamma r = s ^ 2 := (Real.sq_sqrt hg.le).symm
  rw [hss]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  have hr0 : r ≠ 0 := hr.ne'
  norm_num
  field_simp
  ring
lemma R_nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ Np r - (r + 2) ^ 2 * r ^ 6 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℝ, r = 1 + v ^ 2 :=
    ⟨Real.sqrt (r - 1), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have hpos : 0 < (1 + v ^ 2) ^ 4 := by positivity
  have key : (1 + v ^ 2) ^ 4 * (Np (1 + v ^ 2) - (1 + v ^ 2 + 2) ^ 2 * (1 + v ^ 2) ^ 6) =
      3 / 10000 + 7 / 3125 * v ^ 2 + 397 / 50000 * (v ^ 2) ^ 2 + 4539 / 100000 * (v ^ 2) ^ 3
      + 253 / 3125 * (v ^ 2) ^ 4 + 213 / 6250 * (v ^ 2) ^ 5 + 623 / 20000 * (v ^ 2) ^ 6
      + 227 / 2000 * (v ^ 2) ^ 7 + 8469 / 100000 * (v ^ 2) ^ 8 + 13 / 3125 * (v ^ 2) ^ 9
      + 103 / 100000 * (v ^ 2) ^ 10 + 671 / 100000 * (v ^ 2) ^ 11
      + 1 / 100000 * (v ^ 2) ^ 12 := by
    unfold Np Ap Ad gamma; ring
  have : 0 ≤ (1 + v ^ 2) ^ 4 * (Np (1 + v ^ 2) - (1 + v ^ 2 + 2) ^ 2 * (1 + v ^ 2) ^ 6) := by
    rw [key]; positivity
  exact (mul_nonneg_iff_of_pos_left hpos).1 this
lemma Ef_pos (r : ℝ) : 0 < Ef r := Real.exp_pos _
lemma f_eq (r : ℝ) (hr : 0 < r) : exactIntegrand r =
    2 / Real.sqrt 7 * Ef r * ((r + 2) ^ 2 * r ^ 6) / (Real.sqrt (gamma r) * r ^ 9) := by
  have hg := gamma_pos r
  unfold exactIntegrand hubAsRatio
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7)]
  set s := Real.sqrt (gamma r) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hg
  have hss : gamma r = s ^ 2 := (Real.sq_sqrt hg.le).symm
  rw [hss]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  unfold Ef
  field_simp
lemma f_le (r : ℝ) (hr : 1 ≤ r) : exactIntegrand r ≤ Wd r := by
  have hr0 : 0 < r := by linarith
  rw [f_eq r hr0]
  unfold Wd
  have hR := R_nonneg r hr
  have hc : 0 ≤ 2 / Real.sqrt 7 * Ef r / (Real.sqrt (gamma r) * r ^ 9) := by
    have := Ef_pos r; positivity
  have : 2 / Real.sqrt 7 * Ef r * Np r / (Real.sqrt (gamma r) * r ^ 9) -
      2 / Real.sqrt 7 * Ef r * ((r + 2) ^ 2 * r ^ 6) / (Real.sqrt (gamma r) * r ^ 9) =
      2 / Real.sqrt 7 * Ef r / (Real.sqrt (gamma r) * r ^ 9) *
        (Np r - (r + 2) ^ 2 * r ^ 6) := by ring
  nlinarith [mul_nonneg hc hR]
lemma f_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ exactIntegrand r := by
  rw [f_eq r hr]; have := Ef_pos r; have := gamma_pos r; positivity
lemma Wf_eq (r : ℝ) (hr : 0 < r) : Wf r =
    -(2 / Real.sqrt 7) * Ef r * Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) * Ph r⁻¹ := by
  have hg : gamma r = r ^ 2 * (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) := by
    unfold gamma; field_simp
  have hsq : Real.sqrt (gamma r) = r * Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) := by
    rw [hg, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  unfold Wf
  rw [hsq]
  unfold Ap Ph
  field_simp
lemma Ef_tendsto : Tendsto Ef atTop (𝓝 (Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3))) := by
  have h1 : Tendsto (fun r : ℝ => (2 * r + 3) / Real.sqrt 3) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto theta atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have h3 : Continuous (fun x : ℝ => Real.exp ((x - theta 1) / Real.sqrt 3)) := by fun_prop
  exact (h3.tendsto _).comp h2
lemma Wf_tendsto : Tendsto Wf atTop
    (𝓝 (-(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0)) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hS : Tendsto (fun r : ℝ => Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2)) atTop (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.sqrt (1 + 3 * t + 3 * t ^ 2)) := by fun_prop
    have := (hc.tendsto 0).comp hinv
    simp only [mul_zero, add_zero, zero_pow two_ne_zero, Real.sqrt_one] at this
    exact this
  have hP : Tendsto (fun r : ℝ => Ph r⁻¹) atTop (𝓝 (Ph 0)) := by
    have hc : Continuous Ph := by unfold Ph; fun_prop
    exact (hc.tendsto 0).comp hinv
  have hlim := ((Ef_tendsto.const_mul (-(2 / Real.sqrt 7))).mul hS).mul hP
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Wf_eq r hr]
lemma Wf_one : Wf 1 = -2 * (6921 / 6250) := by
  unfold Wf Ef Ap gamma
  simp only [sub_self, zero_div, Real.exp_zero]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  norm_num
lemma integral_bound :
    ∫ x in Set.Ici (1 : ℝ), exactIntegrand x ≤
      -(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0 - Wf 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt Wf (Wd x) x := fun x hx =>
    hasDerivAt_Wf x (by have : (1 : ℝ) ≤ x := hx; linarith)
  have hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ Wd x := fun x hx => by
    have : (1 : ℝ) < x := hx
    exact (f_nonneg x (by linarith)).trans (f_le x this.le)
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos Wf_tendsto
  have hW := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos Wf_tendsto
  rw [← hI]
  by_cases hf : IntegrableOn exactIntegrand (Set.Ioi 1)
  · exact setIntegral_mono_on hf hW measurableSet_Ioi (fun x hx => f_le x (le_of_lt hx))
  · rw [integral_undef hf]
    exact setIntegral_nonneg measurableSet_Ioi hpos
end FLHelp_rho
open FluidGreedyMatching.CliqueBomb FLHelp_rho in
theorem FluidGreedyMatching.CliqueBomb.fl_rho_lt : FluidGreedyMatching.CliqueBomb.rho < (6569 : ℝ) / 10000 := by
  have hI := integral_bound
  rw [Wf_one] at hI
  obtain ⟨xl, xu⟩ := x_bounds
  have hx : terminalSatellite = (Real.sqrt 7)⁻¹ *
      Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) := rfl
  have hlim : -(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0 =
      -2 * (9911 / 20000) * terminalSatellite := by
    rw [hx]; unfold Ph; ring
  rw [hlim] at hI
  unfold rho
  nlinarith
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
namespace FLAsm
theorem pexp_sub_const {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) (a : ℝ) :
    pexp μ (fun x => f x - a) = pexp μ f - a := by
  have h := pexp_add μ f (fun _ => -a)
  simp only [pexp_const] at h
  rw [show (fun x => f x - a) = (fun x => f x + -a) by funext x; ring, h]; ring
theorem pexp_abs_le {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    |pexp μ f| ≤ pexp μ (fun x => |f x|) := by
  rw [abs_le]
  constructor
  · have h1 := pexp_mono μ (fun x => -|f x|) f (fun x _ => neg_abs_le (f x))
    have h2 := pexp_const_mul μ (-1) (fun x => |f x|)
    simp only [neg_one_mul] at h2
    linarith
  · exact pexp_mono μ f (fun x => |f x|) (fun x _ => le_abs_self (f x))
theorem card_bv (n m : ℕ) : Fintype.card (BombVertex n m) = 4 * n + 2 * m := by
  simp [BombVertex, Fintype.card_sum, Fintype.card_prod]
theorem sat_one (n : ℕ) : satellites 1 n = n := by
  simp [satellites]
theorem hubClassCount_le {n m : ℕ} (U : Finset (BombVertex n m)) (c : Fin 4) :
    hubClassCount U c ≤ n := by
  classical
  unfold hubClassCount
  convert Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  simp
theorem pairCount_le {n m : ℕ} (U : Finset (BombVertex n m)) (p q : Bool) :
    pairCount U p q ≤ m := by
  classical
  unfold pairCount
  convert Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
  simp
theorem counts_nonneg {n m : ℕ} (S : RunState (BombVertex n m)) (i : Fin 8) :
    0 ≤ bombCounts S i := by
  fin_cases i <;> simp [bombCounts]
theorem counts_le {n m : ℕ} (S : RunState (BombVertex n m)) (hS : BombInv S) (i : Fin 8) :
    bombCounts S i ≤ 3 * ((n : ℝ) + m) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 := hS.2.2.2
  have e0 : (hubClassCount S.1 0 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 0
  have e1 : (hubClassCount S.1 1 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 1
  have e2 : (hubClassCount S.1 2 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 2
  have e3 : (hubClassCount S.1 3 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 3
  have e4 : (pairCount S.1 true true : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 true true
  have e5 : (pairCount S.1 true false : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 true false
  have e6 : (pairCount S.1 false true : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 false true
  have e7 : (2 * S.2.card : ℝ) ≤ 4 * n + 2 * m := by
    have : 2 * S.2.card ≤ 4 * n + 2 * m := by omega
    exact_mod_cast this
  fin_cases i <;> simp [bombCounts] <;> linarith
theorem counts_init (n m : ℕ) :
    bombCounts ((Finset.univ, ∅) : RunState (BombVertex n m)) =
      ![(n : ℝ), n, n, n, m, 0, 0, 0] := by
  classical
  funext i
  fin_cases i <;> simp [bombCounts, hubClassCount, pairCount]
theorem inv_of_support (σ : ℝ) (κ : Bool) (n : ℕ) (t : ℕ)
    (S : RunState (BombVertex n (satellites σ n)))
    (h : iterLaw (stepLaw (doubleBomb σ κ n) none) (Finset.univ, ∅) t S ≠ 0) : BombInv S := by
  induction t generalizing S with
  | zero =>
    simp only [iterLaw, ne_eq, PMF.pure_apply, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    subst h; exact (fl_step_support σ κ n).1
  | succ t ih =>
    have h' : S ∈ ((iterLaw (stepLaw (doubleBomb σ κ n) none) (Finset.univ, ∅) t).bind
        (stepLaw (doubleBomb σ κ n) none)).support := (PMF.mem_support_iff _ _).2 h
    rw [PMF.mem_support_bind_iff] at h'
    obtain ⟨S₀, hS₀, hS⟩ := h'
    exact ((fl_step_support σ κ n).2 S₀ S (ih S₀ ((PMF.mem_support_iff _ _).1 hS₀))
      ((PMF.mem_support_iff _ _).1 hS)).1
theorem inner_bound (n : ℕ) (t₁ : ℕ) (ht₁ : t₁ ≤ Fintype.card (BombVertex n (satellites 1 n)))
    (S : RunState (BombVertex n (satellites 1 n)))
    (hS : iterLaw (stepLaw (doubleBomb 1 true n) none) (Finset.univ, ∅) t₁ S ≠ 0) :
    |pexp (iterLaw (stepLaw (doubleBomb 1 true n) none) S
        (Fintype.card (BombVertex n (satellites 1 n)) - t₁)) (fun S' => (S'.2.card : ℝ)) -
      (bombCounts S 7 + bombCounts S 4)| ≤ bombCounts S 0 + bombCounts S 1 := by
  have hinv := inv_of_support 1 true n t₁ S hS
  have hend := fl_end_phase 1 true n
  have hterm := hend.1 _ _ t₁ hS
  simp only [Finset.card_univ] at hterm
  set s := Fintype.card (BombVertex n (satellites 1 n)) - t₁ with hs
  have hc : S.1.card + t₁ ≤ Fintype.card (BombVertex n (satellites 1 n)) := by
    rcases hterm with h' | h'
    · rw [h']; simpa using ht₁
    · exact h'
  have hfin : ∀ S', iterLaw (stepLaw (doubleBomb 1 true n) none) S s S' ≠ 0 →
      |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
        (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1 := by
    intro S' hS'
    apply hend.2 S S' s hinv.2.2.1 hS'
    rcases hend.1 S S' s hS' with h | h
    · exact h
    · exact Finset.card_eq_zero.1 (by omega)
  simp only [bombCounts, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk, Matrix.cons_val_zero,
    Fin.mk_one, Matrix.cons_val_one]
  rw [abs_le]
  constructor
  · have := pexp_mono (iterLaw (stepLaw (doubleBomb 1 true n) none) S s)
      (fun _ => (S.2.card : ℝ) + pairCount S.1 true true -
        ((hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1))
      (fun S' : RunState (BombVertex n (satellites 1 n)) => (S'.2.card : ℝ))
      (fun S' hS' => by have := (abs_le.1 (hfin S' hS')).1; linarith)
    rw [pexp_const] at this; linarith
  · have := pexp_mono (iterLaw (stepLaw (doubleBomb 1 true n) none) S s)
      (fun S' : RunState (BombVertex n (satellites 1 n)) => (S'.2.card : ℝ)) (fun _ => (S.2.card : ℝ) +
        pairCount S.1 true true + ((hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1))
      (fun S' hS' => by have := (abs_le.1 (hfin S' hS')).2; linarith)
    rw [pexp_const] at this; linarith
theorem hubAsRatio_pos (R : ℝ) (hR : 1 ≤ R) : 0 < hubAsRatio R := by
  unfold hubAsRatio gamma
  have h1 : 0 < R⁻¹ ^ 2 := by positivity
  have h2 : 0 < Real.sqrt ((R ^ 2 + 3 * R + 3) / 7) := Real.sqrt_pos.2 (by positivity)
  have h3 := Real.exp_pos ((theta R - theta 1) / Real.sqrt 3)
  positivity
theorem coord_le_sqrt {k : ℕ} (v : Fin k → ℝ) (j : Fin k) :
    |v j| ≤ Real.sqrt (∑ i, v i ^ 2) := by
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
    (Finset.mem_univ j)
theorem one_add_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : (1 + x) ^ t ≤ Real.exp (x * t) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) t
set_option maxHeartbeats 4000000 in
theorem core (R : ℝ) (hR : 1 < R) (δ : ℝ) (hδ0 : 0 < δ) (hδe : δ ≤ hubAsRatio R / 2)
    (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      |expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ) - (trajR R 7 + trajR R 4)|
        ≤ 2 * hubAsRatio R + 5 * δ := by
  obtain ⟨T, K, ζ, hT0, hT6, hK0, hζ0, hζT, hζbox, hζlip, hζcons⟩ := fl_trajectory R hR
  set e := hubAsRatio R / 2 with he_def
  have hhR := hubAsRatio_pos R hR.le
  have he : 0 < e := by rw [he_def]; linarith
  obtain ⟨C, hC0, hC⟩ := fl_drift_approx true e he
  obtain ⟨L, hL0, hL⟩ := fl_limDrift_lipschitz true e he
  set A : ℝ := 16 * L + 8 * (C + K) with hA
  set Bc : ℝ := 6 * (8 * (C + K) + 8 * (2 + K) ^ 2) with hBc
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  clear_value A Bc
  have hsmall : Tendsto (fun n : ℕ => 4 * K / ((n + 1 : ℕ) : ℝ) +
      30 * (Real.exp (A * T) * Bc / (δ ^ 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine this.congr (fun n => ?_)
      push_cast; rw [one_div]
    have h2 := (h1.const_mul (4 * K)).add (h1.const_mul (30 * (Real.exp (A * T) * Bc / δ ^ 2)))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr (fun n => ?_)
    have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  filter_upwards [hsmall.eventually (ge_mem_nhds hδ0)] with n hn
  set Nn : ℕ := n + 1 with hNn
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN0 : (0 : ℝ) < N := by linarith
  set m := satellites 1 Nn with hm
  have hmN : m = Nn := sat_one Nn
  set G := doubleBomb 1 true Nn with hG
  set step := stepLaw G none with hstep
  set x₀ : RunState (BombVertex Nn m) := (Finset.univ, ∅) with hx₀
  set t₁ : ℕ := ⌊N * T⌋₊ with ht₁
  have ht₁le : (t₁ : ℝ) ≤ N * T := Nat.floor_le (by positivity)
  have ht₁gt : N * T < t₁ + 1 := Nat.lt_floor_add_one _
  clear_value t₁
  have hcardV : Fintype.card (BombVertex Nn m) = 6 * Nn := by rw [card_bv, hmN]; ring
  have ht₁V : t₁ ≤ Fintype.card (BombVertex Nn m) := by
    rw [hcardV]
    have : (t₁ : ℝ) ≤ 6 * Nn := by
      calc (t₁ : ℝ) ≤ N * T := ht₁le
        _ ≤ N * 6 := by gcongr
        _ = 6 * Nn := by simp only [hN, hNn]; ring
    exact_mod_cast this
  set z : ℕ → Vec 8 := fun t => N • ζ (t / N) with hz
  clear_value z
  have htime : ∀ t : ℕ, t ≤ t₁ → (t : ℝ) / N ∈ Set.Icc 0 T := by
    intro t ht
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN0]
    have : (t : ℝ) ≤ t₁ := by exact_mod_cast ht
    linarith
  have hR0 : (0 : ℝ) < (δ * N) ^ 2 := by positivity
  have heng := fl_engine step x₀ (fun S => bombCounts S) z BombInv
    (fl_step_support 1 true Nn).1
    (fun x y hx hxy => ((fl_step_support 1 true Nn).2 x y hx hxy).1)
    (L / N) ((C + K) / N) (2 + K) ((δ * N) ^ 2) (by positivity) (by positivity) hR0 t₁
    (by
      intro t ht x y hx hxy i
      have hj := ((fl_step_support 1 true Nn).2 x y hx hxy).2 i
      have hzt : |z (t + 1) i - z t i| ≤ K := by
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        have hl := hζlip _ (htime (t + 1) ht) _ (htime t ht.le)
        have hc : |ζ (((t + 1 : ℕ) : ℝ) / N) i - ζ ((t : ℝ) / N) i| ≤
            ‖ζ (((t + 1 : ℕ) : ℝ) / N) - ζ ((t : ℝ) / N)‖ := by
          have := norm_le_pi_norm (ζ (((t + 1 : ℕ) : ℝ) / N) - ζ ((t : ℝ) / N)) i
          rwa [Pi.sub_apply, Real.norm_eq_abs] at this
        have hdiff : |((t + 1 : ℕ) : ℝ) / N - (t : ℝ) / N| = 1 / N := by
          rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [hdiff] at hl
        rw [← mul_sub, abs_mul, abs_of_pos hN0]
        calc N * |ζ (((t + 1 : ℕ) : ℝ) / N) i - ζ ((t : ℝ) / N) i| ≤ N * (K * (1 / N)) := by
              gcongr; linarith
          _ = K := by field_simp
      calc |bombCounts y i - bombCounts x i - (z (t + 1) i - z t i)|
          ≤ |bombCounts y i - bombCounts x i| + |z (t + 1) i - z t i| := abs_sub _ _
        _ ≤ 2 + K := by linarith)
    (by
      intro t ht x hx hΦ i
      set Φ := ∑ j, (bombCounts x j - z t j) ^ 2 with hΦdef
      have hτ := htime t ht.le
      have hτ1 := htime (t + 1) ht
      have hsq : Real.sqrt Φ ≤ δ * N := by
        rw [Real.sqrt_le_left (by positivity)]; exact hΦ
      have hco : ∀ j, |bombCounts x j - N * ζ ((t : ℝ) / N) j| ≤ Real.sqrt Φ := by
        intro j
        have h := coord_le_sqrt (fun j => bombCounts x j - z t j) j
        have hzt : z t j = N * ζ ((t : ℝ) / N) j := by simp only [hz, Pi.smul_apply, smul_eq_mul]
        rw [← hzt]; exact h
      have hζt := hζbox _ hτ
      have hbox : inBox e (N⁻¹ • bombCounts x) := by
        have hbd : ∀ j, |N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j| ≤ δ := by
          intro j
          have h1 := hco j
          rw [show N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j =
            N⁻¹ * (bombCounts x j - N * ζ ((t : ℝ) / N) j) by field_simp, abs_mul,
            abs_of_pos (inv_pos.2 hN0)]
          calc N⁻¹ * |bombCounts x j - N * ζ (↑t / N) j| ≤ N⁻¹ * (δ * N) := by
                gcongr; linarith
            _ = δ := by field_simp
        refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 hN0.le) (counts_nonneg x j)
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd j)).2; linarith [(hζt.1 j).2]
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd 0)).1; linarith [hζt.2.1]
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd 1)).1; linarith [hζt.2.2]
      have hzbox : inBox e (ζ ((t : ℝ) / N)) :=
        ⟨fun j => ⟨(hζt.1 j).1, by linarith [(hζt.1 j).2]⟩, by linarith [hζt.2.1],
          by linarith [hζt.2.2]⟩
      have hub : ∀ j : Fin 4, (j = 0 ∨ j = 1) → 1 ≤ hubClassCount x.1 j := by
        intro j hj
        have hpos : 0 < (hubClassCount x.1 j : ℝ) := by
          rcases hj with rfl | rfl
          · have h : e ≤ N⁻¹ * bombCounts x 0 := hbox.2.1
            have h' : bombCounts x 0 = (hubClassCount x.1 0 : ℝ) := rfl
            rw [h'] at h
            have : 0 < N⁻¹ * (hubClassCount x.1 0 : ℝ) := by linarith
            exact pos_of_mul_pos_right this (inv_nonneg.2 hN0.le)
          · have h : e ≤ N⁻¹ * bombCounts x 1 := hbox.2.2
            have h' : bombCounts x 1 = (hubClassCount x.1 1 : ℝ) := rfl
            rw [h'] at h
            have : 0 < N⁻¹ * (hubClassCount x.1 1 : ℝ) := by linarith
            exact pos_of_mul_pos_right this (inv_nonneg.2 hN0.le)
        exact_mod_cast hpos
      have hdr := fl_drift 1 true Nn x hx (hub 0 (Or.inl rfl)) (hub 1 (Or.inr rfl)) i
      rw [hdr]
      have e1 := hC N (bombCounts x) hN0 hbox i
      have e2 := hL (N⁻¹ • bombCounts x) (ζ ((t : ℝ) / N)) hbox hzbox i
      have hnorm : ‖N⁻¹ • bombCounts x - ζ ((t : ℝ) / N)‖ ≤ Real.sqrt Φ / N := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
        rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          show N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j =
            (bombCounts x j - N * ζ ((t : ℝ) / N) j) / N by field_simp, abs_div,
          abs_of_pos hN0]
        exact div_le_div_of_nonneg_right (hco j) hN0.le
      have e3 : |limDrift true (ζ ((t : ℝ) / N)) i - (z (t + 1) i - z t i)| ≤ K / N := by
        have hc := hζcons ((t : ℝ) / N) (1 / N) hτ.1 (by positivity) (by
          have := hτ1.2
          rw [show ((t + 1 : ℕ) : ℝ) / N = (t : ℝ) / N + 1 / N by push_cast; ring] at this
          exact this)
        have hc' : |ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i -
            1 / N * limDrift true (ζ ((t : ℝ) / N)) i| ≤ K * (1 / N) ^ 2 := by
          have := norm_le_pi_norm (ζ ((t : ℝ) / N + 1 / N) - ζ ((t : ℝ) / N) -
            (1 / N) • limDrift true (ζ ((t : ℝ) / N))) i
          rw [Real.norm_eq_abs] at this
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        have hzz : z (t + 1) i - z t i = N * (ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i) := by
          simp only [hz, Pi.smul_apply, smul_eq_mul]
          rw [show ((t + 1 : ℕ) : ℝ) / N = (t : ℝ) / N + 1 / N by push_cast; ring]
          ring
        rw [hzz]
        have : limDrift true (ζ (↑t / N)) i - N * (ζ (↑t / N + 1 / N) i - ζ (↑t / N) i) =
            -(N * (ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i -
              1 / N * limDrift true (ζ ((t : ℝ) / N)) i)) := by field_simp; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hN0]
        calc N * |ζ (↑t / N + 1 / N) i - ζ (↑t / N) i - 1 / N * limDrift true (ζ (↑t / N)) i|
            ≤ N * (K * (1 / N) ^ 2) := by gcongr
          _ = K / N := by field_simp
      have e2' : |limDrift true (N⁻¹ • bombCounts x) i - limDrift true (ζ ((t : ℝ) / N)) i| ≤
          L / N * Real.sqrt Φ := by
        calc _ ≤ L * ‖N⁻¹ • bombCounts x - ζ ((t : ℝ) / N)‖ := e2
          _ ≤ L * (Real.sqrt Φ / N) := by gcongr
          _ = L / N * Real.sqrt Φ := by ring
      have tri : |exactDrift true (bombCounts x) i - (z (t + 1) i - z t i)| ≤
          |exactDrift true (bombCounts x) i - limDrift true (N⁻¹ • bombCounts x) i| +
          |limDrift true (N⁻¹ • bombCounts x) i - limDrift true (ζ ((t : ℝ) / N)) i| +
          |limDrift true (ζ ((t : ℝ) / N)) i - (z (t + 1) i - z t i)| := by
        have := abs_sub_le (exactDrift true (bombCounts x) i) (limDrift true (N⁻¹ • bombCounts x) i)
          (z (t + 1) i - z t i)
        have := abs_sub_le (limDrift true (N⁻¹ • bombCounts x) i) (limDrift true (ζ ((t : ℝ) / N)) i)
          (z (t + 1) i - z t i)
        linarith
      rw [show (C + K) / N = C / N + K / N by ring]
      linarith)
  have hΦ0 : ∑ j, (bombCounts x₀ j - z 0 j) ^ 2 = 0 := by
    have hc0 : bombCounts x₀ = ![(Nn : ℝ), Nn, Nn, Nn, m, 0, 0, 0] := counts_init Nn m
    have hNN : (Nn : ℝ) = N := rfl
    have hmm : (m : ℝ) = N := by rw [hmN]
    rw [hc0]
    simp only [hz, CharP.cast_eq_zero, zero_div, hζ0, Fin.sum_univ_eight, hNN, hmm]
    simp
  have hpow : (1 + 2 * ((8 : ℕ) : ℝ) * (L / N) + ((8 : ℕ) : ℝ) * ((C + K) / N)) ^ t₁ ≤
      Real.exp (A * T) := by
    have h1 : 1 + 2 * ((8 : ℕ) : ℝ) * (L / N) + ((8 : ℕ) : ℝ) * ((C + K) / N) = 1 + A / N := by
      rw [hA]; push_cast; ring
    rw [h1]
    calc (1 + A / N) ^ t₁ ≤ Real.exp (A / N * t₁) := one_add_pow_le_exp _ (by positivity) _
      _ ≤ Real.exp (A * T) := by
        apply Real.exp_le_exp.2
        rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
        calc A * t₁ ≤ A * (N * T) := by gcongr
          _ = A * T * N := by ring
  have hlin : (t₁ : ℝ) * (((8 : ℕ) : ℝ) * ((C + K) / N) + ((8 : ℕ) : ℝ) * (2 + K) ^ 2) ≤
      N * Bc := by
    have h1 : (C + K) / N ≤ C + K := div_le_self (by positivity) hN1
    have h2 : (t₁ : ℝ) ≤ 6 * N := by nlinarith
    rw [hBc]; push_cast
    calc (t₁ : ℝ) * (8 * ((C + K) / N) + 8 * (2 + K) ^ 2) ≤ (6 * N) * (8 * (C + K) + 8 * (2 + K) ^ 2) := by
          apply mul_le_mul h2 (by linarith) (by positivity) (by positivity)
      _ = N * (6 * (8 * (C + K) + 8 * (2 + K) ^ 2)) := by ring
  set P := pexp (iterLaw step x₀ t₁)
    (fun x => if (δ * N) ^ 2 < ∑ j, (bombCounts x j - z t₁ j) ^ 2 then (1 : ℝ) else 0) with hPdef
  have hP : P ≤ Real.exp (A * T) * Bc / (δ ^ 2 * N) := by
    have h0 := heng
    beta_reduce at h0
    rw [hΦ0, zero_add] at h0
    refine h0.trans ?_
    have hlin0 : 0 ≤ (t₁ : ℝ) * (((8 : ℕ) : ℝ) * ((C + K) / N) + ((8 : ℕ) : ℝ) * (2 + K) ^ 2) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have : 0 ≤ (C + K) / N := div_nonneg (by linarith) hN0.le
      push_cast; nlinarith [sq_nonneg (2 + K)]
    have hm := mul_le_mul hpow hlin hlin0 (Real.exp_pos _).le
    have hd := div_le_div_of_nonneg_right hm (sq_nonneg (δ * N))
    refine hd.trans (le_of_eq ?_)
    field_simp
  have hE : expectedSize G = pexp (iterLaw step x₀ t₁) (fun S =>
      pexp (iterLaw step S (Fintype.card (BombVertex Nn m) - t₁)) (fun S' => (S'.2.card : ℝ))) := by
    have hsplit : Fintype.card (BombVertex Nn m) = t₁ + (Fintype.card (BombVertex Nn m) - t₁) :=
      (Nat.add_sub_cancel' ht₁V).symm
    rw [expectedSize_eq_pexp, runLaw_eq_iterLaw,
      show iterLaw (stepLaw G none) (Finset.univ, ∅) (Fintype.card (BombVertex Nn m)) =
        iterLaw step x₀ (t₁ + (Fintype.card (BombVertex Nn m) - t₁)) by rw [← hsplit],
      iterLaw_add, pexp_bind]
  set g : RunState (BombVertex Nn m) → ℝ := fun S =>
    pexp (iterLaw step S (Fintype.card (BombVertex Nn m) - t₁)) (fun S' => (S'.2.card : ℝ))
    with hg
  set Λ := trajR R 7 + trajR R 4 with hΛ
  have hζTb := hζbox T ⟨hT0.le, le_rfl⟩
  have htr : ∀ j, 0 ≤ trajR R j ∧ trajR R j ≤ 2 := by rw [← hζT]; exact hζTb.1
  have htr0 : trajR R 0 = hubAsRatio R := by simp [trajR]
  have htr1 : trajR R 1 = hubAsRatio R := by simp [trajR]
  set A0 := 2 * hubAsRatio R + 4 * δ + 4 * K / N with hA0def
  have hpt : ∀ S, iterLaw step x₀ t₁ S ≠ 0 → |g S / N - Λ| ≤
      A0 + 30 * (if (δ * N) ^ 2 < ∑ j, (bombCounts S j - z t₁ j) ^ 2 then (1 : ℝ) else 0) := by
    intro S hS
    have hin := inner_bound Nn t₁ ht₁V S hS
    have hinv := inv_of_support 1 true Nn t₁ S hS
    have hcle : ∀ j, bombCounts S j ≤ 6 * N := by
      intro j
      have := counts_le S hinv j
      have hmm : (m : ℝ) = N := by rw [hmN]
      have hNN : (Nn : ℝ) = N := rfl
      rw [hmm, hNN] at this; linarith
    have hc0 := counts_nonneg S
    have hA0nn : 0 ≤ A0 := by
      rw [hA0def]; have := div_nonneg (by linarith : (0:ℝ) ≤ 4 * K) hN0.le; linarith
    have key : |g S / N - Λ| ≤ (bombCounts S 0 + bombCounts S 1) / N +
        |(bombCounts S 7 + bombCounts S 4) / N - Λ| := by
      have h1 : g S / N - Λ = (g S - (bombCounts S 7 + bombCounts S 4)) / N +
          ((bombCounts S 7 + bombCounts S 4) / N - Λ) := by field_simp; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      gcongr
      rw [abs_div, abs_of_pos hN0]
      exact div_le_div_of_nonneg_right hin hN0.le
    by_cases hbad : (δ * N) ^ 2 < ∑ j, (bombCounts S j - z t₁ j) ^ 2
    · 
      rw [if_pos hbad]
      refine key.trans ?_
      have hΛ0 : 0 ≤ Λ := by rw [hΛ]; linarith [(htr 7).1, (htr 4).1]
      have hΛ4 : Λ ≤ 4 := by rw [hΛ]; linarith [(htr 7).2, (htr 4).2]
      have hq : (bombCounts S 7 + bombCounts S 4) / N ≤ 12 := by
        rw [div_le_iff₀ hN0]; linarith [hcle 7, hcle 4]
      have hq0 : 0 ≤ (bombCounts S 7 + bombCounts S 4) / N := by
        have := hc0 7; have := hc0 4; positivity
      have hh : (bombCounts S 0 + bombCounts S 1) / N ≤ 12 := by
        rw [div_le_iff₀ hN0]; linarith [hcle 0, hcle 1]
      have : |(bombCounts S 7 + bombCounts S 4) / N - Λ| ≤ 12 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · 
      rw [if_neg hbad]
      push Not at hbad
      have hsq : Real.sqrt (∑ j, (bombCounts S j - z t₁ j) ^ 2) ≤ δ * N := by
        rw [Real.sqrt_le_left (by positivity)]; exact hbad
      have hT1 : |(t₁ : ℝ) / N - T| ≤ 1 / N := by
        rw [abs_le]; constructor
        · have h1 : (t₁ : ℝ) / N - T = ((t₁ : ℝ) - N * T) / N := by field_simp
          have h2 := div_le_div_of_nonneg_right (show (-1 : ℝ) ≤ t₁ - N * T by linarith) hN0.le
          rw [neg_div] at h2
          rw [h1]; linarith
        · have : (t₁ : ℝ) / N ≤ T := (htime t₁ le_rfl).2
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
      have hlipT := hζlip _ (htime t₁ le_rfl) T ⟨hT0.le, le_rfl⟩
      have hcoord : ∀ j, |bombCounts S j / N - trajR R j| ≤ δ + K / N := by
        intro j
        have h1 : |bombCounts S j - z t₁ j| ≤ δ * N :=
          (coord_le_sqrt (fun j => bombCounts S j - z t₁ j) j).trans hsq
        have hzt : z t₁ j = N * ζ ((t₁ : ℝ) / N) j := by simp only [hz, Pi.smul_apply, smul_eq_mul]
        rw [hzt] at h1
        have h2 : |ζ ((t₁ : ℝ) / N) j - ζ T j| ≤ K / N := by
          have := norm_le_pi_norm (ζ ((t₁ : ℝ) / N) - ζ T) j
          rw [Pi.sub_apply, Real.norm_eq_abs] at this
          calc _ ≤ _ := this
            _ ≤ K * |(t₁ : ℝ) / N - T| := hlipT
            _ ≤ K * (1 / N) := by gcongr
            _ = K / N := by ring
        rw [hζT] at h2
        have h3 : bombCounts S j / N - trajR R j = (bombCounts S j - N * ζ ((t₁ : ℝ) / N) j) / N +
            (ζ ((t₁ : ℝ) / N) j - trajR R j) := by field_simp; ring
        rw [h3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hN0]
        have : |bombCounts S j - N * ζ (↑t₁ / N) j| / N ≤ δ := by
          rw [div_le_iff₀ hN0]; linarith
        linarith
      refine key.trans ?_
      have e0 := hcoord 0; have e1 := hcoord 1; have e4 := hcoord 4; have e7 := hcoord 7
      rw [htr0] at e0; rw [htr1] at e1
      have hh : (bombCounts S 0 + bombCounts S 1) / N ≤ 2 * hubAsRatio R + 2 * (δ + K / N) := by
        rw [add_div]
        have := (abs_le.1 e0).2; have := (abs_le.1 e1).2; linarith
      have hq : |(bombCounts S 7 + bombCounts S 4) / N - Λ| ≤ 2 * (δ + K / N) := by
        rw [hΛ, add_div,
          show bombCounts S 7 / N + bombCounts S 4 / N - (trajR R 7 + trajR R 4) =
            (bombCounts S 7 / N - trajR R 7) + (bombCounts S 4 / N - trajR R 4) by ring]
        refine (abs_add_le _ _).trans ?_
        linarith
      have : 4 * K / N = 4 * (K / N) := by ring
      rw [hA0def]; linarith
  have hfin : |expectedSize G / N - Λ| ≤ A0 + 30 * P := by
    rw [hE]
    have h1 : pexp (iterLaw step x₀ t₁) g / N - Λ = pexp (iterLaw step x₀ t₁) (fun S => g S / N - Λ) := by
      rw [pexp_sub_const]
      congr 1
      rw [div_eq_inv_mul, ← pexp_const_mul]
      congr 1; funext S; rw [div_eq_inv_mul]
    rw [h1]
    refine (pexp_abs_le _ _).trans ?_
    refine (pexp_mono _ _ _ hpt).trans ?_
    rw [pexp_add, pexp_const, pexp_const_mul]
  calc |expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ) - (trajR R 7 + trajR R 4)|
      = |expectedSize G / N - Λ| := rfl
    _ ≤ A0 + 30 * P := hfin
    _ ≤ 2 * hubAsRatio R + 4 * δ + 4 * K / N + 30 * (Real.exp (A * T) * Bc / (δ ^ 2 * N)) := by
        rw [hA0def]; linarith
    _ ≤ 2 * hubAsRatio R + 5 * δ := by
        have : 4 * K / N + 30 * (Real.exp (A * T) * Bc / (δ ^ 2 * N)) ≤ δ := hn
        linarith
end FLAsm
open FLAsm in
theorem FluidGreedyMatching.CliqueBomb.fl_bomb_limit : Tendsto (bombRatio 1 true) atTop (𝓝 rho) := by
  obtain ⟨_, hh, hΛ⟩ := fl_limits
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ R in atTop, 1 < R ∧ hubAsRatio R < ε / 20 ∧
      |trajR R 7 + trajR R 4 - 3 * rho| < ε / 2 := by
    refine (eventually_gt_atTop 1).and ((hh.eventually (gt_mem_nhds (by linarith))).and ?_)
    have := hΛ.eventually (Metric.ball_mem_nhds (3 * rho) (by linarith : (0:ℝ) < ε / 2))
    filter_upwards [this] with R hR
    simpa [Real.dist_eq] using hR
  obtain ⟨R, hR1, hRh, hRΛ⟩ := hev.exists
  have hpos := hubAsRatio_pos R hR1.le
  set δ := min (min (hubAsRatio R / 2) (ε / 20)) 1 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hδe : δ ≤ hubAsRatio R / 2 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 20 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := (core R hR1 δ hδ0 hδe hδ1).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  have hc := hn₀ n hn
  have hmn : (matchingNumber (doubleBomb 1 true (n + 1)) : ℝ) = 3 * ((n + 1 : ℕ) : ℝ) := by
    rw [fl_matching_number, sat_one]; push_cast; ring
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrat : bombRatio 1 true n =
      (expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ)) / 3 := by
    unfold bombRatio expectedRatio
    rw [hmn]; field_simp
  rw [Real.dist_eq, hrat]
  set E := expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ)
  have h1 : |E / 3 - rho| = |(E - (trajR R 7 + trajR R 4)) + (trajR R 7 + trajR R 4 - 3 * rho)| / 3 := by
    rw [show (E - (trajR R 7 + trajR R 4)) + (trajR R 7 + trajR R 4 - 3 * rho) = 3 * (E / 3 - rho) by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    ring
  rw [h1]
  have h2 := abs_add_le (E - (trajR R 7 + trajR R 4)) (trajR R 7 + trajR R 4 - 3 * rho)
  have : |E - (trajR R 7 + trajR R 4)| ≤ 2 * hubAsRatio R + 5 * δ := hc
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith
end
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
theorem solution :
    IntegrableOn exactIntegrand (Set.Ici (1 : ℝ)) volume ∧
    Tendsto (bombRatio 1 true) atTop (𝓝 rho) ∧
    rho < (6569 : ℝ) / 10000 ∧
    approximationRatio ≤ (6569 : ℝ) / 10000 := by
  refine ⟨fl_limits.1, fl_bomb_limit, fl_rho_lt, ?_⟩
  have hle : ∀ n : ℕ, approximationRatio ≤ bombRatio 1 true n := by
    intro n
    unfold bombRatio
    apply fl_approx_le
    rw [fl_matching_number]
    omega
  have : approximationRatio ≤ rho := ge_of_tendsto' fl_bomb_limit hle
  linarith [fl_rho_lt]
end
