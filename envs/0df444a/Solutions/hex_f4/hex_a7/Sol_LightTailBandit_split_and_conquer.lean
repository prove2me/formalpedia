-- Prove2me | solution 1 for LightTailBandit.split_and_conquer
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:54:56.280682+00:00
-- url     : https://prove2.me/submissions/d1889a40-c89a-4dfb-a40a-b2948930d91c

import Mathlib
import Definitions.hex_19.hex_c3.Def_FoundationsRL_Bandits_pullCount
import Definitions.hex_97.hex_77.Def_LightTailBandit_IsNoiseModel
import Definitions.hex_51.hex_e3.Def_LightTailBandit_reward
import Definitions.hex_f2.hex_2c.Def_LightTailBandit_pseudoRegret
import Definitions.hex_56.hex_01.Def_LightTailBandit_rad
import Definitions.hex_ac.hex_77.Def_LightTailBandit_IsUCBRun
import Definitions.hex_94.hex_1d.Def_LightTailBandit_IsSERun
import Definitions.hex_56.hex_6f.Def_LightTailBandit_goodEvent

open MeasureTheory ProbabilityTheory FoundationsRL.Bandits

open LightTailBandit

theorem solution {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    (θ : Fin K → ℝ) (hgap : ∀ k, gap θ k ≤ 1)
    (h : ℕ → Fin K) (b : Fin K) (hb : θ b = θstar θ) (x : ℝ) (hx : 2 * K ≤ x)
    (hR : x * (1 - 1 / (2 * Real.sqrt K)) ≤ pseudoRegret θ T h) :
    ∃ k, k ≠ b ∧
      (((x - 2 * K) / (4 * K) ≤ ((pullCount h T k : ℝ) - 1) * gap θ k ∧ inA0 T h b k) ∨
        ((x - 2 * K) / (4 * T) ≤ gap θ k ∧ ¬ inA0 T h b k)) := by
  by_contra hcon
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hTr : (0 : ℝ) < T := by
    have : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hx0 : 0 ≤ x - 2 * K := by linarith
  have hA : 0 ≤ (x - 2 * K) / (4 * K) := div_nonneg hx0 (by positivity)
  have hB : 0 ≤ (x - 2 * K) / (4 * T) := div_nonneg hx0 (by positivity)
  have hsumN : ∑ k : Fin K, (pullCount h T k : ℝ) = T := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := h) (s := Finset.range T)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_range] at h1
    unfold pullCount
    exact_mod_cast h1.symm
  have hk : ∀ k, (pullCount h T k : ℝ) * gap θ k ≤
      (x - 2 * K) / (4 * K) + 1 + (pullCount h T k : ℝ) * ((x - 2 * K) / (4 * T)) := by
    intro k
    have hn0 : (0 : ℝ) ≤ pullCount h T k := Nat.cast_nonneg _
    have hnB := mul_nonneg hn0 hB
    by_cases hkb : k = b
    · have h0 : gap θ k = 0 := by rw [hkb, gap, hb, sub_self]
      rw [h0, mul_zero]
      linarith
    · by_cases hA0 : inA0 T h b k
      · have h1 : ((pullCount h T k : ℝ) - 1) * gap θ k < (x - 2 * K) / (4 * K) := by
          by_contra hc
          exact hcon ⟨k, hkb, Or.inl ⟨not_lt.mp hc, hA0⟩⟩
        have h2 := hgap k
        have e : (pullCount h T k : ℝ) * gap θ k =
            ((pullCount h T k : ℝ) - 1) * gap θ k + gap θ k := by ring
        rw [e]
        linarith
      · have h1 : gap θ k < (x - 2 * K) / (4 * T) := by
          by_contra hc
          exact hcon ⟨k, hkb, Or.inr ⟨not_lt.mp hc, hA0⟩⟩
        have h2 := mul_le_mul_of_nonneg_left h1.le hn0
        linarith
  have hsum : pseudoRegret θ T h ≤ x / 2 := by
    unfold pseudoRegret
    calc ∑ k, (pullCount h T k : ℝ) * gap θ k
        ≤ ∑ k : Fin K, ((x - 2 * K) / (4 * K) + 1 +
            (pullCount h T k : ℝ) * ((x - 2 * K) / (4 * T))) :=
          Finset.sum_le_sum (fun k _ => hk k)
      _ = (K : ℝ) * ((x - 2 * K) / (4 * K) + 1) + T * ((x - 2 * K) / (4 * T)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, hsumN]
          simp
          ring
      _ = x / 2 := by
          field_simp
          ring
  have hsq : 1 < Real.sqrt K := by
    have h1 : Real.sqrt 1 < Real.sqrt K := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rwa [Real.sqrt_one] at h1
  have hlt : 1 / (2 * Real.sqrt K) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hxpos : 0 < x := by linarith
  have : x * (1 / 2) < x * (1 - 1 / (2 * Real.sqrt K)) :=
    mul_lt_mul_of_pos_left (by linarith) hxpos
  linarith
