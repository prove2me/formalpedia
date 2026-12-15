-- Prove2me | solution 1 for UncrowdedColoring.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:05:00.377077+00:00
-- url     : https://prove2.me/submissions/f3a0afa2-7e1f-40e8-91d8-9a3541d8d416

import Mathlib
import Definitions.hex_42.hex_49.Def_UncrowdedColoring_paramState

open UncrowdedColoring

lemma pow_succ_sub_le (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ (n + 1) - a ^ (n + 1) ≤ (n + 1) * (b - a) * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : 0 ≤ b := ha.trans hab
    have h1 : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have h2 : b * (b ^ (n + 1) - a ^ (n + 1)) ≤ b * ((n + 1) * (b - a) * b ^ n) :=
      mul_le_mul_of_nonneg_left ih hb
    have h3 : (b - a) * a ^ (n + 1) ≤ (b - a) * b ^ (n + 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    push_cast
    have e1 : b ^ (n + 1 + 1) - a ^ (n + 1 + 1) = b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by ring
    have e2 : ((n : ℝ) + 1 + 1) * (b - a) * b ^ (n + 1) = b * ((n + 1) * (b - a) * b ^ n) + (b - a) * b ^ (n + 1) := by ring
    rw [e1, e2]
    linarith

lemma pow_succ_sub_ge (n : ℕ) (a c : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c) :
    c ≤ (a + c) ^ (n + 1) - a ^ (n + 1) := by
  have h0 : (0:ℝ) ≤ a := by linarith
  have h1 : a ^ n ≤ (a + c) ^ n := pow_le_pow_left₀ h0 (by linarith) _
  have h2 : 1 ≤ a ^ n := one_le_pow₀ ha
  have h3 : (a + c) * a ^ n ≤ (a + c) * (a + c) ^ n := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : c * 1 ≤ c * a ^ n := mul_le_mul_of_nonneg_left h2 hc
  have e1 : (a + c) ^ (n + 1) = (a + c) * (a + c) ^ n := by ring
  have e2 : a ^ (n + 1) = a * a ^ n := by ring
  rw [e1, e2]
  nlinarith

lemma exp_neg_div_le (u η : ℝ) (hu0 : 0 ≤ u) (huη : u ≤ η) (hη1 : η < 1) :
    Real.exp (-(u / (1 - η))) ≤ 1 - u := by
  have h1 : 0 < 1 - η := by linarith
  have hz : 0 ≤ u / (1 - η) := div_nonneg hu0 h1.le
  have h2 : u / (1 - η) + 1 ≤ Real.exp (u / (1 - η)) := Real.add_one_le_exp _
  rw [Real.exp_neg]
  have hpos : 0 < u / (1 - η) + 1 := by linarith
  calc (Real.exp (u / (1 - η)))⁻¹ ≤ (u / (1 - η) + 1)⁻¹ := inv_anti₀ hpos h2
    _ ≤ 1 - u := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have : u / (1 - η) + 1 = (u + (1 - η)) / (1 - η) := by field_simp
      rw [this, mul_div_assoc', le_div_iff₀ h1]
      nlinarith

set_option maxHeartbeats 1000000 in
lemma core (n' : ℕ) (α δ η ρ0 ρmax : ℝ) (s : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : 0 < ρ0)
    (H2 : ρ0 * (((1 + δ) / (1 - δ)) ^ (n' + 1)) ^ s ≤ ρmax)
    (H4 : α ^ (n' + 1) * ρmax * (n' + 1) * (1 / (α * (1 - η))) ^ n' ≤ η)
    (t q β γ kp : ℕ → ℝ)
    (hkp : ∀ m, kp m = 1 - α ^ (n' + 1) * t m / q m ^ (n' + 1) *
      ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))
    (ht : ∀ m, t (m + 1) = (1 + δ) ^ (n' + 1) * t m * kp m ^ (n' + 1))
    (hq : ∀ m, q (m + 1) = (1 - δ) * q m * kp m)
    (hβ : ∀ m, β (m + 1) = β m * (1 - α * kp m))
    (hγ : ∀ m, γ (m + 1) = γ m + β m)
    (hβ0 : β 0 = 1) (hγ0 : γ 0 = 0) (hq0 : 0 < q 0) (ht0 : t 0 = ρ0 * q 0 ^ (n' + 1)) :
    ∀ m, m + 1 ≤ s →
      (0 < q m ∧ t m = ρ0 * (((1 + δ) / (1 - δ)) ^ (n' + 1)) ^ m * q m ^ (n' + 1)) ∧
      ((1 - α) ^ m ≤ β m ∧ β m ≤ (1 - α * (1 - η)) ^ m) ∧
      (0 ≤ γ m ∧ γ m ≤ (1 - (1 - α * (1 - η)) ^ m) / (α * (1 - η)) ∧ (1 ≤ m → 1 ≤ γ m)) ∧
      (1 - η ≤ kp m ∧ kp m ≤ 1 ∧ α ^ (n' + 1) * ρ0 * β m ≤ 1 - kp m ∧
        1 - kp m ≤ α ^ (n' + 1) * ρmax * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1))) ∧
      q 0 * (1 - δ) ^ m * Real.exp (-(α ^ (n' + 1) * ρmax / (1 - η) * γ m ^ (n' + 1))) ≤ q m := by
  set r := ((1 + δ) / (1 - δ)) ^ (n' + 1) with hr
  set x := 1 - α * (1 - η) with hx
  have hy0 : 0 < α * (1 - η) := mul_pos hα0 (by linarith)
  have hy1 : α * (1 - η) < 1 := by nlinarith
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hr1 : 1 ≤ r := by
    rw [hr]
    apply one_le_pow₀
    rw [le_div_iff₀ (by linarith)]; linarith
  have hρmax : 0 < ρmax := lt_of_lt_of_le (by nlinarith [one_le_pow₀ hr1 (n := s)]) H2
  have hαN : 0 < α ^ (n' + 1) := pow_pos hα0 _
  -- keep bounds from the rest
  have keepB : ∀ m, m + 1 ≤ s →
      (0 < q m ∧ t m = ρ0 * r ^ m * q m ^ (n' + 1)) →
      ((1 - α) ^ m ≤ β m ∧ β m ≤ x ^ m) →
      (0 ≤ γ m ∧ γ m ≤ (1 - x ^ m) / (α * (1 - η)) ∧ (1 ≤ m → 1 ≤ γ m)) →
      (1 - η ≤ kp m ∧ kp m ≤ 1 ∧ α ^ (n' + 1) * ρ0 * β m ≤ 1 - kp m ∧
        1 - kp m ≤ α ^ (n' + 1) * ρmax * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1))) := by
    intro m hm ⟨hqm, htm⟩ ⟨hβl, hβu⟩ ⟨hγ0', hγu, hγ1⟩
    have hβ0' : 0 ≤ β m := le_trans (pow_nonneg (by linarith) _) hβl
    have hxm1 : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
    have hxm0 : 0 ≤ x ^ m := pow_nonneg hx0 _
    have hβ1 : β m ≤ 1 := hβu.trans hxm1
    set X := (γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1) with hX
    have hrm : r ^ m ≤ r ^ s := pow_le_pow_right₀ hr1 (by omega)
    have hrm1 : 1 ≤ r ^ m := one_le_pow₀ hr1
    have hρm : ρ0 * r ^ m ≤ ρmax := le_trans (mul_le_mul_of_nonneg_left hrm hρ0.le) H2
    have hkpm : 1 - kp m = α ^ (n' + 1) * (ρ0 * r ^ m) * X := by
      rw [hkp m, htm]
      have : q m ^ (n' + 1) ≠ 0 := (pow_pos hqm _).ne'
      field_simp
      ring
    have hG : γ m + β m ≤ 1 / (α * (1 - η)) := by
      have h1 : γ m + β m ≤ (1 - x ^ m) / (α * (1 - η)) + x ^ m := by linarith
      have h2 : x ^ m ≤ x ^ m / (α * (1 - η)) := by
        rw [le_div_iff₀ hy0]; nlinarith
      have h3 : (1 - x ^ m) / (α * (1 - η)) + x ^ m / (α * (1 - η)) = 1 / (α * (1 - η)) := by
        rw [← add_div]; ring
      linarith
    have hXu : X ≤ (n' + 1) * (1 / (α * (1 - η))) ^ n' := by
      have h1 := pow_succ_sub_le n' (γ m) (γ m + β m) hγ0' (by linarith)
      have h2 : (γ m + β m) ^ n' ≤ (1 / (α * (1 - η))) ^ n' :=
        pow_le_pow_left₀ (by linarith) hG _
      have h3 : ((n' : ℝ) + 1) * (γ m + β m - γ m) * (γ m + β m) ^ n' ≤
          (n' + 1) * 1 * (1 / (α * (1 - η))) ^ n' := by
        apply mul_le_mul _ h2 (pow_nonneg (by linarith) _) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      linarith
    have hXl : β m ≤ X := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        rw [hX, hβ0, hγ0]; simp
      · exact pow_succ_sub_ge n' (γ m) (β m) (hγ1 hpos) hβ0'
    have hX0 : 0 ≤ X := hβ0'.trans hXl
    have hup : 1 - kp m ≤ η := by
      rw [hkpm]
      calc α ^ (n' + 1) * (ρ0 * r ^ m) * X
          ≤ α ^ (n' + 1) * ρmax * ((n' + 1) * (1 / (α * (1 - η))) ^ n') := by
            apply mul_le_mul _ hXu hX0 (by positivity)
            exact mul_le_mul_of_nonneg_left hρm hαN.le
        _ = α ^ (n' + 1) * ρmax * (n' + 1) * (1 / (α * (1 - η))) ^ n' := by ring
        _ ≤ η := H4
    have hlow : α ^ (n' + 1) * ρ0 * β m ≤ 1 - kp m := by
      rw [hkpm]
      apply mul_le_mul _ hXl hβ0' (by positivity)
      apply mul_le_mul_of_nonneg_left _ hαN.le
      nlinarith
    have hup2 : 1 - kp m ≤ α ^ (n' + 1) * ρmax * X := by
      rw [hkpm]
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hρm hαN.le
    have : 0 ≤ α ^ (n' + 1) * ρ0 * β m := by positivity
    exact ⟨by linarith, by linarith, hlow, hup2⟩
  have main : ∀ m, m + 1 ≤ s →
      (0 < q m ∧ t m = ρ0 * r ^ m * q m ^ (n' + 1)) ∧
      ((1 - α) ^ m ≤ β m ∧ β m ≤ x ^ m) ∧
      (0 ≤ γ m ∧ γ m ≤ (1 - x ^ m) / (α * (1 - η)) ∧ (1 ≤ m → 1 ≤ γ m)) ∧
      q 0 * (1 - δ) ^ m * Real.exp (-(α ^ (n' + 1) * ρmax / (1 - η) * γ m ^ (n' + 1))) ≤ q m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨⟨hq0, by simpa using ht0⟩, ⟨by simp [hβ0], by simp [hβ0]⟩,
        ⟨by simp [hγ0], by simp [hγ0], by simp⟩, ?_⟩
      simp [hγ0]
    | succ m ih =>
      intro hm
      obtain ⟨⟨hqm, htm⟩, ⟨hβl, hβu⟩, ⟨hγ0', hγu, hγ1⟩, hq5⟩ := ih (by omega)
      obtain ⟨hk1, hk2, hk3, hk4⟩ := keepB m (by omega) ⟨hqm, htm⟩ ⟨hβl, hβu⟩ ⟨hγ0', hγu, hγ1⟩
      have hkpos : 0 < kp m := by linarith
      have hβ0' : 0 ≤ β m := le_trans (pow_nonneg (by linarith) _) hβl
      have hd' : 0 < 1 - δ := by linarith
      have hak1 : α * kp m ≤ α := mul_le_of_le_one_right hα0.le hk2
      have hak2 : α * (1 - η) ≤ α * kp m := mul_le_mul_of_nonneg_left hk1 hα0.le
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hq]; positivity
      · rw [ht, hq, htm, hr]
        have : (1 - δ) ≠ 0 := hd'.ne'
        rw [div_pow, pow_succ (((1 + δ) ^ (n' + 1) / (1 - δ) ^ (n' + 1))) m, mul_pow, mul_pow]
        field_simp
      · rw [hβ, pow_succ]
        apply mul_le_mul hβl _ (by linarith) hβ0'
        linarith
      · rw [hβ, pow_succ]
        apply mul_le_mul hβu _ (by linarith) (pow_nonneg hx0 _)
        rw [hx]; linarith
      · rw [hγ]; linarith
      · rw [hγ]
        have : (1 - x ^ (m + 1)) / (α * (1 - η)) = (1 - x ^ m) / (α * (1 - η)) + x ^ m := by
          rw [pow_succ, div_add' _ _ _ hy0.ne']
          congr 1
          rw [hx]; ring
        rw [this]; linarith
      · intro _
        rw [hγ]
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; rw [hβ0, hγ0]; simp
        · have := hγ1 hpos; linarith
      · rw [hq, hγ]
        set c := α ^ (n' + 1) * ρmax / (1 - η) with hc
        have hu : Real.exp (-((1 - kp m) / (1 - η))) ≤ kp m := by
          have := exp_neg_div_le (1 - kp m) η (by linarith) (by linarith) hη1
          linarith
        have hmono : Real.exp (-(c * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))) ≤
            Real.exp (-((1 - kp m) / (1 - η))) := by
          apply Real.exp_le_exp.2
          apply neg_le_neg
          rw [hc, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hk4 (by linarith)
        have hsplit : Real.exp (-(c * (γ m + β m) ^ (n' + 1))) =
            Real.exp (-(c * γ m ^ (n' + 1))) *
              Real.exp (-(c * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, pow_succ]
        have h5 : Real.exp (-(c * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))) ≤ kp m :=
          hmono.trans hu
        have hA : 0 ≤ q 0 * (1 - δ) ^ m * Real.exp (-(c * γ m ^ (n' + 1))) := by positivity
        calc q 0 * ((1 - δ) ^ m * (1 - δ)) * (Real.exp (-(c * γ m ^ (n' + 1))) *
              Real.exp (-(c * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))))
            = (1 - δ) * (q 0 * (1 - δ) ^ m * Real.exp (-(c * γ m ^ (n' + 1)))) *
              Real.exp (-(c * ((γ m + β m) ^ (n' + 1) - γ m ^ (n' + 1)))) := by ring
          _ ≤ (1 - δ) * q m * kp m := by
            apply mul_le_mul _ h5 (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hq5 hd'.le
  intro m hm
  obtain ⟨h1, h2, h3, h5⟩ := main m hm
  exact ⟨h1, h2, h3, keepB m hm h1 h2 h3, h5⟩

structure Good (n' : ℕ) (ε d : ℝ) : Prop where
  hd : 1 ≤ d
  hL : Real.exp 1 ≤ Real.log d
  hδ3 : delta (n' + 2) ε d ≤ 1 / 3
  hδs : 3 * (delta (n' + 2) ε d * numSteps ε d) ≤ Real.log ((1 + ε) / (1 + 5 * eta ε))
  hδs2 : delta (n' + 2) ε d * numSteps ε d ≤ 1 / 2

lemma delta_pos (n' : ℕ) (ε d : ℝ) (hd : 1 ≤ d) : 0 < delta (n' + 2) ε d := by
  unfold delta
  exact Real.rpow_pos_of_pos (by linarith) _

lemma H2_inst (n' : ℕ) (ε d : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (g : Good n' ε d) :
    Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) *
      (((1 + delta (n' + 2) ε d) / (1 - delta (n' + 2) ε d)) ^ (n' + 1)) ^ numSteps ε d ≤
    Real.log d / ((1 + 5 * eta ε) ^ (n' + 1) * (n' + 1)) := by
  set δ := delta (n' + 2) ε d with hδ
  have hδ0 : 0 < δ := delta_pos n' ε d g.hd
  have hδ3 := g.hδ3
  have hη : 0 < eta ε := by unfold eta; linarith
  have hLg : 0 < Real.log d := lt_of_lt_of_le (Real.exp_pos 1) g.hL
  have h1 : (1 + δ) / (1 - δ) ≤ Real.exp (3 * δ) := by
    have : (1 + δ) / (1 - δ) ≤ 1 + 3 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [Real.add_one_le_exp (3 * δ)]
  have h0 : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) (by linarith)
  have h2 : ((1 + δ) / (1 - δ)) ^ numSteps ε d ≤ (1 + ε) / (1 + 5 * eta ε) := by
    calc ((1 + δ) / (1 - δ)) ^ numSteps ε d ≤ Real.exp (3 * δ) ^ numSteps ε d :=
          pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (3 * (δ * numSteps ε d)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log ((1 + ε) / (1 + 5 * eta ε))) := Real.exp_le_exp.2 g.hδs
      _ = (1 + ε) / (1 + 5 * eta ε) := Real.exp_log (by positivity)
  have h3 : (((1 + δ) / (1 - δ)) ^ (n' + 1)) ^ numSteps ε d ≤
      ((1 + ε) / (1 + 5 * eta ε)) ^ (n' + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 _) h2 _
  calc _ ≤ Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) * ((1 + ε) / (1 + 5 * eta ε)) ^ (n' + 1) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.log d / ((1 + 5 * eta ε) ^ (n' + 1) * (n' + 1)) := by
        rw [div_pow]; field_simp

lemma H4_inst (n' : ℕ) (ε d : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hLg : 0 < Real.log d) :
    alpha ε d ^ (n' + 1) * (Real.log d / ((1 + 5 * eta ε) ^ (n' + 1) * (n' + 1))) * (n' + 1) *
      (1 / (alpha ε d * (1 - eta ε))) ^ n' ≤ eta ε := by
  have hη : 0 < eta ε := by unfold eta; linarith
  have hη1 : eta ε < 1 / 6 := by unfold eta; linarith
  set η := eta ε with hηdef
  have hα : 0 < alpha ε d := by unfold alpha; positivity
  have hαL : alpha ε d * Real.log d = η := by unfold alpha; rw [div_mul_cancel₀ _ hLg.ne']
  set α := alpha ε d
  have key : α ^ n' * (1 / (α * (1 - η))) ^ n' = (1 / (1 - η)) ^ n' := by
    rw [← mul_pow]; congr 1; field_simp
  have hb : 1 / (1 - η) / (1 + 5 * η) ≤ 1 := by
    rw [div_div, div_le_one (by nlinarith)]; nlinarith
  have hb0 : 0 ≤ 1 / (1 - η) / (1 + 5 * η) := by
    apply div_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
  have hpow : (1 / (1 - η) / (1 + 5 * η)) ^ n' ≤ 1 := pow_le_one₀ hb0 hb
  have e : α ^ (n' + 1) * (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1))) * (n' + 1) *
      (1 / (α * (1 - η))) ^ n' =
      (α * Real.log d) * (α ^ n' * (1 / (α * (1 - η))) ^ n') / (1 + 5 * η) ^ n' / (1 + 5 * η) := by
    field_simp
    ring
  rw [e, key, hαL, mul_div_assoc, ← div_pow]
  have h1 : η * (1 / (1 - η) / (1 + 5 * η)) ^ n' ≤ η := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma H3_inst (ε d : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hL : Real.exp 1 ≤ Real.log d) :
    (Real.log d ^ 2)⁻¹ ≤ (1 - alpha ε d) ^ numSteps ε d := by
  have hη : 0 < eta ε := by unfold eta; linarith
  have hη1 : eta ε < 1 / 6 := by unfold eta; linarith
  set η := eta ε with hηdef
  set Lg := Real.log d with hLgdef
  have hLg : 0 < Lg := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hLg1 : 1 ≤ Lg := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hLL : 1 ≤ Real.log Lg := by
    rw [Real.le_log_iff_exp_le hLg]; exact hL
  set LL := Real.log Lg with hLLdef
  have hαdef : alpha ε d = η / Lg := rfl
  have hα0 : 0 < alpha ε d := by rw [hαdef]; positivity
  have hα1 : alpha ε d ≤ 1 / 6 := by
    rw [hαdef, div_le_iff₀ hLg]; nlinarith
  set α := alpha ε d
  have hs : (numSteps ε d : ℝ) ≤ (1 + η) * Lg * LL / (η * (1 - η)) + 1 := by
    have hnn : 0 ≤ (1 + η) * Lg * LL / (η * (1 - η)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hLg.le) (by linarith))
        (mul_nonneg hη.le (by linarith))
    exact (Nat.ceil_lt_add_one hnn).le
  have hsα : (numSteps ε d : ℝ) * α ≤ (1 + η) * LL / (1 - η) + α := by
    have : ((1 + η) * Lg * LL / (η * (1 - η)) + 1) * α = (1 + η) * LL / (1 - η) + α := by
      rw [hαdef]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hs hα0.le
  have h75 : (1 + η) * LL / (1 - η) ≤ 7 / 5 * LL := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hfin : (numSteps ε d : ℝ) * (α / (1 - α)) ≤ 2 * LL := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hbase : Real.exp (-(α / (1 - α))) ≤ 1 - α :=
    exp_neg_div_le α α hα0.le le_rfl (by linarith)
  calc (Lg ^ 2)⁻¹ = Real.exp (-(2 * LL)) := by
        rw [Real.exp_neg, show 2 * LL = LL + LL by ring, Real.exp_add, hLLdef, Real.exp_log hLg, sq]
    _ ≤ Real.exp (-((numSteps ε d : ℝ) * (α / (1 - α)))) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(α / (1 - α))) ^ numSteps ε d := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - α) ^ numSteps ε d := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _

lemma hcast (n' : ℕ) : (((n' + 2 : ℕ) : ℝ) - 1) = (n' : ℝ) + 1 := by push_cast; ring

set_option maxHeartbeats 1000000 in
lemma facts (n' : ℕ) (ε d : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (g : Good n' ε d) :
    ∀ m, m + 1 ≤ numSteps ε d →
    (0 < (paramState (n' + 2) ε d m).q ∧
      Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) ≤
        (paramState (n' + 2) ε d m).t / (paramState (n' + 2) ε d m).q ^ (n' + 1) ∧
      (paramState (n' + 2) ε d m).t / (paramState (n' + 2) ε d m).q ^ (n' + 1) ≤
        Real.log d / ((1 + 5 * eta ε) ^ (n' + 1) * (n' + 1))) ∧
    ((Real.log d ^ 2)⁻¹ ≤ (paramState (n' + 2) ε d m).β ∧
      (paramState (n' + 2) ε d m).β ≤ (1 - alpha ε d * (1 - eta ε)) ^ m) ∧
    ((1 ≤ m → 1 ≤ (paramState (n' + 2) ε d m).γ) ∧
      (paramState (n' + 2) ε d m).γ ≤ Real.log d / (eta ε * (1 - eta ε))) ∧
    (1 - eta ε ≤ keepOf (n' + 2) ε d (paramState (n' + 2) ε d m) ∧
      keepOf (n' + 2) ε d (paramState (n' + 2) ε d m) ≤ 1 ∧
      (eta ε / (1 + ε)) ^ (n' + 1) / (n' + 1) * (Real.log d ^ (n' + 2))⁻¹ ≤
        1 - keepOf (n' + 2) ε d (paramState (n' + 2) ε d m)) ∧
    (paramState (n' + 2) ε d 0).q * (1 / 2) *
        Real.exp (-(Real.log d * (1 / ((1 + 5 * eta ε) * (1 - eta ε) ^ 2)) / (n' + 1))) ≤
      (paramState (n' + 2) ε d m).q := by
  have hη : 0 < eta ε := by unfold eta; linarith
  have hη1 : eta ε < 1 / 6 := by unfold eta; linarith
  have hLg : 0 < Real.log d := lt_of_lt_of_le (Real.exp_pos 1) g.hL
  have hLg1 : 1 ≤ Real.log d := by
    have := Real.add_one_le_exp (1 : ℝ); linarith [g.hL]
  have hd0 : 0 < d := by linarith [g.hd]
  have hαdef : alpha ε d = eta ε / Real.log d := rfl
  have hα0 : 0 < alpha ε d := by rw [hαdef]; positivity
  have hα1 : alpha ε d < 1 := by
    rw [hαdef, div_lt_one hLg]; linarith
  have hδ0 := delta_pos n' ε d g.hd
  have hδ1 : delta (n' + 2) ε d < 1 := by linarith [g.hδ3]
  have hH2 := H2_inst n' ε d hε hε₁ g
  have hH3 := H3_inst ε d hε hε₁ g.hL
  have hq0 : 0 < (paramState (n' + 2) ε d 0).q := by
    show 0 < (1 + ε) * ((((n' + 2 : ℕ) : ℝ) - 1) * (d / Real.log d)) ^ (1 / (((n' + 2 : ℕ) : ℝ) - 1))
    rw [hcast]
    positivity
  have ht0 : (paramState (n' + 2) ε d 0).t =
      Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) * (paramState (n' + 2) ε d 0).q ^ (n' + 1) := by
    show d = Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) *
      ((1 + ε) * ((((n' + 2 : ℕ) : ℝ) - 1) * (d / Real.log d)) ^ (1 / (((n' + 2 : ℕ) : ℝ) - 1))) ^ (n' + 1)
    rw [hcast, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have : 1 / ((n' : ℝ) + 1) * ((n' + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
    field_simp
  set r := ((1 + delta (n' + 2) ε d) / (1 - delta (n' + 2) ε d)) ^ (n' + 1) with hr
  have hr1 : 1 ≤ r := by
    rw [hr]
    apply one_le_pow₀
    rw [le_div_iff₀ (by linarith)]; linarith
  have hρ0 : 0 < Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)) := by positivity
  have C := core n' (alpha ε d) (delta (n' + 2) ε d) (eta ε)
    (Real.log d / ((1 + ε) ^ (n' + 1) * (n' + 1)))
    (Real.log d / ((1 + 5 * eta ε) ^ (n' + 1) * (n' + 1))) (numSteps ε d)
    hα0 hα1 hη (by linarith) hδ0 hδ1 hρ0 hH2 (H4_inst n' ε d hε hε₁ hLg)
    (fun m => (paramState (n' + 2) ε d m).t) (fun m => (paramState (n' + 2) ε d m).q)
    (fun m => (paramState (n' + 2) ε d m).β) (fun m => (paramState (n' + 2) ε d m).γ)
    (fun m => keepOf (n' + 2) ε d (paramState (n' + 2) ε d m))
    (fun m => rfl) (fun m => rfl) (fun m => rfl) (fun m => rfl) (fun m => rfl) rfl rfl hq0 ht0
  intro m hm
  obtain ⟨⟨hq, ht⟩, ⟨hβl, hβu⟩, ⟨hγ0, hγu, hγ1⟩, ⟨hk1, hk2, hk3, _⟩, hq5⟩ := C m hm
  rw [← hr] at ht
  set S := paramState (n' + 2) ε d m with hS
  have hx0 : 0 ≤ 1 - alpha ε d * (1 - eta ε) := by nlinarith
  have hx1 : 1 - alpha ε d * (1 - eta ε) ≤ 1 := by nlinarith
  have hy0 : 0 < alpha ε d * (1 - eta ε) := mul_pos hα0 (by linarith)
  have hrm1 : 1 ≤ r ^ m := one_le_pow₀ hr1
  have hrms : r ^ m ≤ r ^ numSteps ε d := pow_le_pow_right₀ hr1 (by omega)
  have hG : 1 / (alpha ε d * (1 - eta ε)) = Real.log d / (eta ε * (1 - eta ε)) := by
    rw [hαdef]; field_simp
  have hγG : S.γ ≤ Real.log d / (eta ε * (1 - eta ε)) := by
    rw [← hG]
    refine hγu.trans (div_le_div_of_nonneg_right ?_ hy0.le)
    linarith [pow_nonneg hx0 m]
  refine ⟨⟨hq, ?_, ?_⟩, ⟨?_, hβu⟩, ⟨hγ1, hγG⟩, ⟨hk1, hk2, ?_⟩, ?_⟩
  · rw [ht, mul_div_assoc, div_self (pow_pos hq _).ne', mul_one]
    nlinarith
  · rw [ht, mul_div_assoc, div_self (pow_pos hq _).ne', mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left hrms hρ0.le) hH2
  · refine hH3.trans (le_trans ?_ hβl)
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  · refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (hH3.trans (le_trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega : m ≤ numSteps ε d)) hβl))
      (by positivity)) hk3)
    rw [hαdef, div_pow, div_pow, pow_succ (Real.log d) (n' + 1)]
    have hA : Real.log d ^ (n' + 1) ≠ 0 := (pow_pos hLg _).ne'
    have hB : (1 + ε) ^ (n' + 1) ≠ 0 := (pow_pos (by linarith) _).ne'
    generalize Real.log d ^ (n' + 1) = A at hA
    generalize (1 + ε) ^ (n' + 1) = B at hB
    generalize eta ε ^ (n' + 1) = E
    field_simp
  · -- (e)
    set δ := delta (n' + 2) ε d with hδ
    have h1 : (1 : ℝ) / 2 ≤ (1 - δ) ^ m := by
      have hb : 1 + (numSteps ε d : ℝ) * (-δ) ≤ (1 + -δ) ^ numSteps ε d :=
        one_add_mul_le_pow (by linarith) _
      have hc : (1 - δ) ^ numSteps ε d ≤ (1 - δ) ^ m :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have := g.hδs2
      have e : (1 + -δ) = 1 - δ := by ring
      rw [e] at hb
      nlinarith
    set η := eta ε with hηd
    have hbase : 1 ≤ (1 + 5 * η) * (1 - η) := by nlinarith
    have hpw : 1 ≤ ((1 + 5 * η) * (1 - η)) ^ n' := one_le_pow₀ hbase
    have h2 : alpha ε d ^ (n' + 1) * (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1))) / (1 - η) *
        S.γ ^ (n' + 1) ≤ Real.log d * (1 / ((1 + 5 * η) * (1 - η) ^ 2)) / (n' + 1) := by
      have hγp : S.γ ^ (n' + 1) ≤ (Real.log d / (η * (1 - η))) ^ (n' + 1) :=
        pow_le_pow_left₀ hγ0 hγG _
      have h1η : 0 < 1 - η := by linarith
      have b : (η / Real.log d) * (Real.log d / (η * (1 - η))) = 1 / (1 - η) := by field_simp
      have e : alpha ε d ^ (n' + 1) * (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1))) / (1 - η) *
          (Real.log d / (η * (1 - η))) ^ (n' + 1) =
          Real.log d / (n' + 1) * (1 / ((1 + 5 * η) ^ (n' + 1) * (1 - η) ^ (n' + 2))) := by
        have e0 : alpha ε d ^ (n' + 1) * (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1))) / (1 - η) *
          (Real.log d / (η * (1 - η))) ^ (n' + 1) =
          (alpha ε d ^ (n' + 1) * (Real.log d / (η * (1 - η))) ^ (n' + 1)) *
            (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1)) / (1 - η)) := by ring
        rw [e0, hαdef, ← mul_pow, b, one_div_pow, pow_succ (1 - η) (n' + 1)]
        have hQ : (1 - η) ^ (n' + 1) ≠ 0 := (pow_pos h1η _).ne'
        have hP : (1 + 5 * η) ^ (n' + 1) ≠ 0 := (pow_pos (by linarith) _).ne'
        generalize (1 - η) ^ (n' + 1) = Q at hQ
        generalize (1 + 5 * η) ^ (n' + 1) = P at hP
        field_simp
      have h3 : (1 : ℝ) / ((1 + 5 * η) ^ (n' + 1) * (1 - η) ^ (n' + 2)) ≤
          1 / ((1 + 5 * η) * (1 - η) ^ 2) := by
        have hp : 0 < (1 + 5 * η) * (1 - η) ^ 2 := mul_pos (by linarith) (pow_pos h1η 2)
        apply one_div_le_one_div_of_le hp
        have : (1 + 5 * η) ^ (n' + 1) * (1 - η) ^ (n' + 2) =
            ((1 + 5 * η) * (1 - η)) ^ n' * ((1 + 5 * η) * (1 - η) ^ 2) := by
          rw [mul_pow]; ring
        rw [this]
        nlinarith
      calc _ ≤ alpha ε d ^ (n' + 1) * (Real.log d / ((1 + 5 * η) ^ (n' + 1) * (n' + 1))) / (1 - η) *
            (Real.log d / (η * (1 - η))) ^ (n' + 1) :=
              mul_le_mul_of_nonneg_left hγp (div_nonneg (by positivity) h1η.le)
        _ = Real.log d / (n' + 1) * (1 / ((1 + 5 * η) ^ (n' + 1) * (1 - η) ^ (n' + 2))) := e
        _ ≤ Real.log d / (n' + 1) * (1 / ((1 + 5 * η) * (1 - η) ^ 2)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    refine le_trans ?_ hq5
    apply mul_le_mul _ (Real.exp_le_exp.2 (neg_le_neg h2)) (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left h1 hq0.le

open Filter Topology Asymptotics

lemma delta_eq (n' : ℕ) (ε d : ℝ) :
    delta (n' + 2) ε d = d ^ (-((eta ε / 6) / ((n' : ℝ) + 1))) := by
  unfold delta; rw [hcast, neg_div]

lemma ev_ds (n' : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ d in atTop, delta (n' + 2) ε d * numSteps ε d ≤ τ := by
  have hη : 0 < eta ε := by unfold eta; linarith
  have hη1 : eta ε < 1 / 6 := by unfold eta; linarith
  set a := (eta ε / 6) / ((n' : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  set C := (1 + eta ε) / (eta ε * (1 - eta ε)) with hC
  have hden : 0 < eta ε * (1 - eta ε) := mul_pos hη (by linarith)
  have hC0 : 0 < C := div_pos (by linarith) hden
  have h1 := (isLittleO_log_rpow_rpow_atTop 2 ha0).bound (show 0 < τ / (2 * C) by positivity)
  have h2 := (tendsto_rpow_neg_atTop ha0).eventually_le_const (show (0 : ℝ) < τ / 2 by positivity)
  have h3 := eventually_ge_atTop (1 : ℝ)
  have h4 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [h1, h2, h3, h4] with d h1 h2 h3 h4
  rw [delta_eq]
  have hd0 : 0 < d := by linarith
  have hLg0 : 0 < Real.log d := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hd0.le _)] at h1
  have hLL : Real.log (Real.log d) ≤ Real.log d :=
    (Real.log_le_sub_one_of_pos hLg0).trans (by linarith)
  have hLL0 : 0 ≤ Real.log (Real.log d) := Real.log_nonneg h4
  have hs : (numSteps ε d : ℝ) ≤ C * Real.log d ^ 2 + 1 := by
    have hnn : 0 ≤ (1 + eta ε) * Real.log d * Real.log (Real.log d) / (eta ε * (1 - eta ε)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hLg0.le) hLL0) hden.le
    have h6 : (numSteps ε d : ℝ) ≤
        (1 + eta ε) * Real.log d * Real.log (Real.log d) / (eta ε * (1 - eta ε)) + 1 :=
      (Nat.ceil_lt_add_one hnn).le
    have h5 : (1 + eta ε) * Real.log d * Real.log (Real.log d) / (eta ε * (1 - eta ε)) ≤
        C * Real.log d ^ 2 := by
      rw [hC, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hden.le
      have := mul_le_mul_of_nonneg_left hLL hLg0.le
      nlinarith
    linarith
  have hpos : 0 < d ^ (-a) := Real.rpow_pos_of_pos hd0 _
  have hmul : d ^ (-a) * d ^ a = 1 := by rw [← Real.rpow_add hd0]; simp
  calc d ^ (-a) * (numSteps ε d : ℝ) ≤ d ^ (-a) * (C * Real.log d ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hs hpos.le
    _ = C * (d ^ (-a) * Real.log d ^ 2) + d ^ (-a) := by ring
    _ ≤ C * (d ^ (-a) * (τ / (2 * C) * d ^ a)) + τ / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        have := mul_le_mul_of_nonneg_left this hC0.le
        linarith
    _ = τ := by
        rw [show d ^ (-a) * (τ / (2 * C) * d ^ a) = τ / (2 * C) * (d ^ (-a) * d ^ a) by ring, hmul]
        field_simp
        ring

lemma ev_good (n' : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) : ∀ᶠ d in atTop, Good n' ε d := by
  have hη : 0 < eta ε := by unfold eta; linarith
  have hτ1 : 0 < Real.log ((1 + ε) / (1 + 5 * eta ε)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by linarith)]; unfold eta; linarith
  have ha0 : 0 < (eta ε / 6) / ((n' : ℝ) + 1) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    (tendsto_rpow_neg_atTop ha0).eventually_le_const (show (0 : ℝ) < 1 / 3 by norm_num),
    ev_ds n' ε hε hε₁ (Real.log ((1 + ε) / (1 + 5 * eta ε)) / 3) (by positivity),
    ev_ds n' ε hε hε₁ (1 / 2) (by norm_num)] with d h1 h2 h3 h4 h5
  refine ⟨h1, h2, ?_, by linarith, h5⟩
  rw [delta_eq]; exact h3

lemma kappa_lt (η : ℝ) (h0 : 0 < η) (h1 : η < 1 / 6) :
    1 / ((1 + 5 * η) * (1 - η) ^ 2) < 1 - η := by
  have hp : 0 < (1 + 5 * η) * (1 - η) ^ 2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
  rw [div_lt_iff₀ hp]
  have e : (1 - η) * ((1 + 5 * η) * (1 - η) ^ 2) - 1 = η * ((2 - 12 * η) + η ^ 2 * (14 - 5 * η)) := by
    ring
  have : 0 < η * ((2 - 12 * η) + η ^ 2 * (14 - 5 * η)) := by
    apply mul_pos h0
    have : 0 ≤ η ^ 2 * (14 - 5 * η) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  linarith

theorem solution (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      (∀ i : ℕ, 1 ≤ i → i + 1 ≤ numSteps ε d →
        -- (S1)
        (gammaSeq k ε d 1 = 0 ∧ 1 ≤ gammaSeq k ε d (i + 1) ∧
          gammaSeq k ε d (i + 1) ≤ Real.log d / (eta ε * (1 - eta ε))) ∧
        -- (S2)
        (1 - eta ε ≤ keep k ε d i ∧ c * Real.log d ^ (-(k : ℤ)) ≤ 1 - keep k ε d i) ∧
        -- (S3)
        (1 - alpha ε d ≤ uncolor k ε d i ∧
          uncolor k ε d i ≤ 1 - alpha ε d * (1 - eta ε))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ numSteps ε d →
        -- (S4)
        (Real.log d ^ (-2 : ℤ) ≤ betaSeq k ε d i ∧
          betaSeq k ε d i ≤ (1 - alpha ε d * (1 - eta ε)) ^ (i - 1)) ∧
        -- (S5)
        (Real.log d / ((1 + ε) ^ (k - 1) * ((k : ℝ) - 1)) ≤
            tSeq k ε d i / qSeq k ε d i ^ (k - 1) ∧
          tSeq k ε d i / qSeq k ε d i ^ (k - 1) ≤
            Real.log d / ((1 + 5 * eta ε) ^ (k - 1) * ((k : ℝ) - 1))))) ∧
    -- (S6)
    ∀ K : ℝ, ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d → ∀ i : ℕ, 1 ≤ i → i ≤ numSteps ε d →
      K * d ^ (eta ε / ((k : ℝ) - 1)) ≤ qSeq k ε d i := by
  obtain ⟨n', rfl⟩ : ∃ n', k = n' + 2 := ⟨k - 2, by omega⟩
  have hη : 0 < eta ε := by unfold eta; linarith
  have hη1 : eta ε < 1 / 6 := by unfold eta; linarith
  have hsub : n' + 2 - 1 = n' + 1 := rfl
  constructor
  · refine ⟨(eta ε / (1 + ε)) ^ (n' + 1) / (n' + 1), by positivity, ?_⟩
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (ev_good n' ε hε hε₁)
    refine ⟨⌈a⌉₊, fun d hd => ?_⟩
    have g := ha d ((Nat.le_ceil a).trans hd)
    have F := facts n' ε d hε hε₁ g
    have hLg : 0 < Real.log d := lt_of_lt_of_le (Real.exp_pos 1) g.hL
    have hα0 : 0 < alpha ε d := by unfold alpha; positivity
    constructor
    · intro i hi1 hi2
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      obtain ⟨_, _, ⟨hγ1, hγu⟩, _, _⟩ := F (m + 1) hi2
      obtain ⟨_, _, _, ⟨hk1, hk2, hk3⟩, _⟩ := F m (by omega)
      have hu : uncolor (n' + 2) ε d (m + 1) =
          1 - alpha ε d * keepOf (n' + 2) ε d (paramState (n' + 2) ε d m) := rfl
      refine ⟨⟨rfl, hγ1 (by omega), hγu⟩, ⟨hk1, ?_⟩, ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast]; exact hk3
      · rw [hu]; nlinarith
      · rw [hu]; nlinarith
    · intro i hi1 hi2
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      obtain ⟨⟨hq, hρl, hρu⟩, ⟨hβl, hβu⟩, _, _, _⟩ := F m hi2
      refine ⟨⟨?_, hβu⟩, ?_, ?_⟩
      · rw [zpow_neg, zpow_ofNat]; exact hβl
      · rw [hcast]; simp only [hsub]; exact hρl
      · rw [hcast]; simp only [hsub]; exact hρu
  · intro K
    set η := eta ε with hηd
    set N : ℝ := (n' : ℝ) + 1 with hN
    have hN0 : 0 < N := by positivity
    have hN1 : 1 ≤ N := by rw [hN]; linarith [(Nat.cast_nonneg n' : (0:ℝ) ≤ n')]
    set κ := 1 / ((1 + 5 * η) * (1 - η) ^ 2) with hκ
    have hκlt : κ < 1 - η := kappa_lt η hη hη1
    set θ := 1 - η - κ with hθ
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    have e1 := (isLittleO_log_rpow_atTop (show 0 < θ / 2 by positivity)).bound one_pos
    have e2 := (Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_mul_const (show 0 < θ / (2 * N) by positivity))).eventually_ge_atTop
        (2 * K / (1 + ε))
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ev_good n' ε hε hε₁).and (e1.and e2))
    refine ⟨⌈a⌉₊, fun d hd i hi1 hi2 => ?_⟩
    obtain ⟨g, hLd, hK⟩ := ha d ((Nat.le_ceil a).trans hd)
    simp only [Function.comp] at hK
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    obtain ⟨_, _, _, _, hq5⟩ := facts n' ε d hε hε₁ g m hi2
    have hd0 : 0 < d := by linarith [g.hd]
    have hLg : 0 < Real.log d := lt_of_lt_of_le (Real.exp_pos 1) g.hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLg,
      abs_of_nonneg (Real.rpow_nonneg hd0.le _), one_mul] at hLd
    have hq0def : (paramState (n' + 2) ε d 0).q =
        (1 + ε) * (N * (d / Real.log d)) ^ (1 / N) := by
      show (1 + ε) * ((((n' + 2 : ℕ) : ℝ) - 1) * (d / Real.log d)) ^ (1 / (((n' + 2 : ℕ) : ℝ) - 1)) = _
      rw [hcast]
    rw [hq0def] at hq5
    refine le_trans ?_ hq5
    rw [hcast]
    have hbase : d ^ (1 - θ / 2) ≤ N * (d / Real.log d) := by
      have h1 : d ^ (1 - θ / 2) * d ^ (θ / 2) = d := by
        rw [← Real.rpow_add hd0]; simp
      have h2 : d ^ (1 - θ / 2) ≤ d / Real.log d := by
        rw [le_div_iff₀ hLg]
        calc d ^ (1 - θ / 2) * Real.log d ≤ d ^ (1 - θ / 2) * d ^ (θ / 2) :=
              mul_le_mul_of_nonneg_left hLd (Real.rpow_nonneg hd0.le _)
          _ = d := h1
      have h3 : 0 ≤ d / Real.log d := by positivity
      nlinarith
    have hr : Real.exp (Real.log d * ((1 - θ / 2) * (1 / N))) ≤ (N * (d / Real.log d)) ^ (1 / N) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hd0.le _) hbase (show 0 ≤ 1 / N by positivity)
      rwa [← Real.rpow_mul hd0.le, Real.rpow_def_of_pos hd0] at this
    have he1 : d ^ (η / N) = Real.exp (Real.log d * (η / N)) := Real.rpow_def_of_pos hd0 _
    have hsplit : Real.exp (Real.log d * ((1 - θ / 2) * (1 / N))) *
        Real.exp (-(Real.log d * κ / N)) =
        Real.exp (Real.log d * (η / N)) * Real.exp (Real.log d * (θ / (2 * N))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hθ]; field_simp; ring
    rw [he1]
    have hε1 : 0 < 1 + ε := by linarith
    calc K * Real.exp (Real.log d * (η / N))
        = (1 + ε) / 2 * Real.exp (Real.log d * (η / N)) * (2 * K / (1 + ε)) := by field_simp
      _ ≤ (1 + ε) / 2 * Real.exp (Real.log d * (η / N)) * Real.exp (Real.log d * (θ / (2 * N))) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (1 + ε) / 2 * (Real.exp (Real.log d * ((1 - θ / 2) * (1 / N))) *
            Real.exp (-(Real.log d * κ / N))) := by rw [hsplit]; ring
      _ ≤ (1 + ε) / 2 * ((N * (d / Real.log d)) ^ (1 / N) * Real.exp (-(Real.log d * κ / N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)) (by positivity)
      _ = _ := by ring
