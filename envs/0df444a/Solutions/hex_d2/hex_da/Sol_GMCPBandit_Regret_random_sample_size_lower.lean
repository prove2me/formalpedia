-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_size_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:49:54.559331+00:00
-- url     : https://prove2.me/submissions/7407e344-9c4e-41be-9c0f-bece72785772

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_97.hex_d8.Thm_GMCPBandit_Regret_proposition_2

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma size_randomSet_mono {K : ℕ} (t0 t0' : ℝ) (h : t0' ≤ t0) (v : ℕ → ℝ) (u : ℕ → Fin K)
    (k : Fin K) (T : ℕ) : randomSet t0' v u k T ⊆ randomSet t0 v u k T := by
  classical
  unfold randomSet
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  refine ⟨hs.1, ?_, hs.2.2⟩
  unfold explore at hs ⊢
  refine hs.2.1.trans (min_le_min_left _ ?_)
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {K : ℕ} (hK : 2 ≤ K) (C0 : ℝ) (hC0 : 20 ≤ C0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A)
    (T : ℕ) (hT : max ((2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1) (Real.exp 1) ≤ (T : ℝ))
    (k : Fin K) :
    ENNReal.ofReal (1 - 2 / ((T : ℝ) + 1)) ≤
      P {ω | C0 * Real.log ((T : ℝ) + 1) / 4 ≤
        ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ)} := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hT1 : (2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1 ≤ (T : ℝ) := (le_max_left _ _).trans hT
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hCK : 40 ≤ C0 * K := by nlinarith
  -- condition of Proposition 2 with C0/2
  have hT2 : (2 * (C0 / 2) * K + 1) ^ 2 / Real.exp 1 ^ 2 < (T : ℝ) := by
    have h1 : (C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 + 1 < (2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 := by
      rw [div_add_one (by positivity), div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    have : 2 * (C0 / 2) * K = C0 * K := by ring
    rw [this]; linarith
  have hprop := proposition_2 hK (C0 / 2) (2 * (C0 / 2) * K) (by linarith) rfl P V A hVA T hT2 k
  refine hprop.trans (measure_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hsub := size_randomSet_mono (2 * C0 * K) (2 * (C0 / 2) * K) (by nlinarith)
    (fun s => V s ω) (fun s => A s ω) k T
  have hcard : ((randomSet (2 * (C0 / 2) * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
      ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  -- log bound
  set L := Real.log ((T : ℝ) + 1) with hL
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have hsq : (2 * C0 * K + 1) ^ 2 ≤ Real.exp 1 ^ 2 * ((T : ℝ) + 1) := by
    have := hT1
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)] at this
    nlinarith
  have hlog : Real.log (2 * (C0 / 2) * K + 1) ≤ 1 + L / 2 := by
    have h1 : Real.log (2 * (C0 / 2) * K + 1) ≤ Real.log (2 * C0 * K + 1) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log ((2 * C0 * K + 1) ^ 2) ≤ Real.log (Real.exp 1 ^ 2 * ((T : ℝ) + 1)) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_mul (by positivity) hT0.ne', Real.log_pow, Real.log_exp] at h2
    push_cast at h2
    linarith
  have hfin : C0 * L / 4 ≤ C0 / 2 * (1 + L - Real.log (2 * (C0 / 2) * K + 1)) := by
    have : L / 2 ≤ 1 + L - Real.log (2 * (C0 / 2) * K + 1) := by linarith
    nlinarith
  linarith [hω.1]

