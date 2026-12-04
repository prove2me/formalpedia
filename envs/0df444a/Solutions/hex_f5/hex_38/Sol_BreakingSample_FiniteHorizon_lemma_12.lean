-- Prove2me | solution 1 for BreakingSample.FiniteHorizon.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:35:00.703716+00:00
-- url     : https://prove2.me/submissions/c937cdbd-6014-4a5a-85d6-18ea1f43b03e

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_ca.hex_43.Def_BreakingSample_FiniteHorizon_Model

namespace BreakingSampleFHAux

open BreakingSample.FiniteHorizon FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] {H : ℕ}

theorem prop_lt (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (h : ℕ)
    (hh : h < H) (s : S) :
    propagate P π ρ h s = ρ ⟨h, hh⟩ s +
      ∑ s', P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) s' * propagate P π ρ (h + 1) s' := by
  rw [propagate, dif_pos hh]

theorem prop_ge (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (h : ℕ)
    (hh : H ≤ h) (s : S) : propagate P π ρ h s = 0 := by
  rw [propagate, dif_neg (by omega)]

theorem prop_nonneg (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, 0 ≤ ρ h s) (h : ℕ) (s : S) :
    0 ≤ propagate P π ρ h s := by
  have key : ∀ n h, h + n = H → ∀ s, 0 ≤ propagate P π ρ h s := by
    intro n
    induction n with
    | zero => intro h hn s; rw [prop_ge P π ρ h (by omega) s]
    | succ n ih =>
      intro h hn s
      rw [prop_lt P π ρ h (by omega) s]
      exact add_nonneg (hρ _ _) (Finset.sum_nonneg fun y _ =>
        mul_nonneg ((hP _ _ _).1 y) (ih (h + 1) (by omega) y))
  by_cases hh : h ≤ H
  · exact key (H - h) h (by omega) s
  · rw [prop_ge P π ρ h (by omega) s]

theorem prop_le (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, ρ h s ≤ 1) (h : ℕ) (s : S) :
    propagate P π ρ h s ≤ H := by
  have key : ∀ n : ℕ, ∀ h, h + n = H → ∀ s, propagate P π ρ h s ≤ n := by
    intro n
    induction n with
    | zero => intro h hn s; rw [prop_ge P π ρ h (by omega) s]; simp
    | succ n ih =>
      intro h hn s
      rw [prop_lt P π ρ h (by omega) s]
      have hh : h < H := by omega
      have h2 : ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y ≤ n := by
        calc _ ≤ ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * (n : ℝ) := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (ih (h + 1) (by omega) y) ((hP _ _ _).1 y)
          _ = n := by rw [← Finset.sum_mul, (hP _ _ _).2, one_mul]
      have := hρ ⟨h, hh⟩ s
      push_cast
      linarith
  by_cases hh : h ≤ H
  · refine le_trans (key (H - h) h (by omega) s) ?_
    exact_mod_cast Nat.sub_le H h
  · rw [prop_ge P π ρ h (by omega) s]; positivity

/-- The next-level reward `√Var_{P_{h,π}}(V_{h+1})`. -/
noncomputable def sigR (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) :
    Fin H → S → ℝ :=
  fun h s => Real.sqrt (varStep P π h (propagate P π ρ (h.val + 1)) s)

theorem stepW (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, 0 ≤ ρ h s) (B : ℝ)
    (hB : ∀ k s, propagate P π ρ k s ≤ B) (t : ℝ) (ht : 0 < t) :
    ∀ n : ℕ, ∀ h, h + n = H → ∀ s, propagate P π (sigR P π ρ) h s ≤
      (2 * B * propagate P π ρ h s - propagate P π ρ h s ^ 2) / (2 * t) + t * n / 2 := by
  intro n
  induction n with
  | zero =>
    intro h hn s
    rw [prop_ge P π _ h (by omega) s, prop_ge P π ρ h (by omega) s]
    simp
  | succ n ih =>
    intro h hn s
    have hh : h < H := by omega
    have hp0 := (hP ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).1
    have hp1 := (hP ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).2
    have ha := hρ ⟨h, hh⟩ s
    have hVB := hB h s
    have ihy := fun y => ih (h + 1) (by omega) y
    rw [prop_lt P π ρ h hh s] at hVB
    rw [prop_lt P π (sigR P π ρ) h hh s, prop_lt P π ρ h hh s]
    have hsig : sigR P π ρ ⟨h, hh⟩ s = Real.sqrt
        (∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y ^ 2 -
          (∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y) ^ 2) := rfl
    rw [hsig]
    generalize P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) = p at hp0 hp1 hVB ⊢
    generalize ρ ⟨h, hh⟩ s = a at ha hVB ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = ∑ y, p y * propagate P π ρ (h + 1) y := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ m2, m2 = ∑ y, p y * propagate P π ρ (h + 1) y ^ 2 := ⟨_, rfl⟩
    rw [← hm] at hVB
    rw [← hm, ← hm2]
    have hvar : 0 ≤ m2 - m ^ 2 := by
      have e : ∑ y, p y * (propagate P π ρ (h + 1) y - m) ^ 2 = m2 - m ^ 2 := by
        have : ∀ y, p y * (propagate P π ρ (h + 1) y - m) ^ 2 =
            p y * propagate P π ρ (h + 1) y ^ 2 - 2 * m * (p y * propagate P π ρ (h + 1) y) +
              m ^ 2 * p y := fun y => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp1, ← hm, ← hm2]
        ring
      rw [← e]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (sq_nonneg _)
    have hσ : Real.sqrt (m2 - m ^ 2) ≤ (m2 - m ^ 2) / (2 * t) + t / 2 := by
      have h2 := Real.sq_sqrt hvar
      have h3 := sq_nonneg (Real.sqrt (m2 - m ^ 2) - t)
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith
    have hI : ∑ y, p y * propagate P π (sigR P π ρ) (h + 1) y ≤
        (2 * B * m - m2) / (2 * t) + t * n / 2 := by
      calc _ ≤ ∑ y, p y * ((2 * B * propagate P π ρ (h + 1) y -
              propagate P π ρ (h + 1) y ^ 2) / (2 * t) + t * n / 2) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ihy y) (hp0 y)
        _ = _ := by
            have : ∀ y, p y * ((2 * B * propagate P π ρ (h + 1) y -
                propagate P π ρ (h + 1) y ^ 2) / (2 * t) + t * n / 2) =
                (2 * B * (p y * propagate P π ρ (h + 1) y) -
                  p y * propagate P π ρ (h + 1) y ^ 2) / (2 * t) + p y * (t * n / 2) :=
              fun y => by ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, ← hm, ← hm2]
    have hnum : m2 - m ^ 2 + (2 * B * m - m2) ≤ 2 * B * (a + m) - (a + m) ^ 2 := by
      nlinarith [mul_nonneg ha (by linarith : 0 ≤ B - a - m),
        mul_nonneg ha (by linarith : 0 ≤ B - m)]
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * t)
    rw [add_div] at hdiv
    push_cast
    linarith

theorem lvl (P : Fin H → S → A → S → ℝ) (r : Fin H → S → A → ℝ) (hM : IsFHMDP P r)
    (π : Fin H → S → A) (hH : 0 < H) :
    ∀ l : ℕ, (∀ h s, 0 ≤ auxReward P r π l h s) ∧
      ∀ k s, propagate P π (auxReward P r π l) k s ≤ Real.sqrt H ^ l * H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hr0 : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHr
  have hr2 : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHr.le
  intro l
  induction l with
  | zero =>
    refine ⟨fun h s => (hM.2 h s (π h s)).1, fun k s => ?_⟩
    rw [pow_zero, one_mul]
    exact prop_le P hM.1 π _ (fun h s => (hM.2 h s (π h s)).2) k s
  | succ l ih =>
    refine ⟨fun h s => Real.sqrt_nonneg _, fun k s => ?_⟩
    obtain ⟨B, hBd⟩ : ∃ B, B = Real.sqrt H ^ l * H := ⟨_, rfl⟩
    have hB0 : 0 < B := by rw [hBd]; positivity
    rw [← hBd] at ih
    have e : auxReward P r π (l + 1) = sigR P π (auxReward P r π l) := rfl
    rw [e]
    by_cases hk : k ≤ H
    · have h1 := stepW P hM.1 π _ ih.1 B ih.2 (B / Real.sqrt H) (by positivity) (H - k) k
        (by omega) s
      have h2 : 2 * B * propagate P π (auxReward P r π l) k s -
          propagate P π (auxReward P r π l) k s ^ 2 ≤ B ^ 2 := by
        nlinarith [sq_nonneg (B - propagate P π (auxReward P r π l) k s)]
      have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (B / Real.sqrt H))
      have h4 : ((H - k : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H k
      have h5 : B / Real.sqrt H * ((H - k : ℕ) : ℝ) / 2 ≤ B / Real.sqrt H * H / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : B ^ 2 / (2 * (B / Real.sqrt H)) + B / Real.sqrt H * H / 2 =
          Real.sqrt H ^ (l + 1) * H := by
        have e1 : Real.sqrt H ^ (l + 1) * H = B * Real.sqrt H := by rw [hBd]; ring
        have e2 : B / Real.sqrt H * H / 2 = B * Real.sqrt H / 2 := by
          nth_rewrite 2 [← hr2]
          field_simp
        rw [e1, e2]
        field_simp
        ring
      linarith
    · rw [prop_ge P π _ k (by omega) s]; positivity

end BreakingSampleFHAux

open BreakingSample.FiniteHorizon

theorem solution {S A : Type} [Fintype S] {H : ℕ}
    (P : Fin H → S → A → S → ℝ) (r : Fin H → S → A → ℝ) (hM : IsFHMDP P r) (π : Fin H → S → A) :
    ∀ (h : Fin H) (l : ℕ),
      ‖propagate P π (auxReward P r π l) h.val‖ ≤ Real.sqrt (3 * (H : ℝ)) ^ l * H := by
  intro h l
  have hH : 0 < H := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact h.elim0)
  obtain ⟨h1, h2⟩ := BreakingSampleFHAux.lvl P r hM π hH l
  have hle : Real.sqrt H ^ l * H ≤ Real.sqrt (3 * (H : ℝ)) ^ l * H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])) l)
      (Nat.cast_nonneg H)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (BreakingSampleFHAux.prop_nonneg P hM.1 π _ h1 _ s)]
  exact le_trans (h2 _ s) hle
