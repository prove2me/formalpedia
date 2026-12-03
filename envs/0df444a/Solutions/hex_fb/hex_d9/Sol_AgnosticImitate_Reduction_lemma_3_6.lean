-- Prove2me | solution 1 for AgnosticImitate.Reduction.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:29:02.391581+00:00
-- url     : https://prove2.me/submissions/28615986-54bf-40ed-bfac-52f742dec6ed

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Definitions.hex_ba.hex_60.Def_AgnosticImitate_Reduction_Losses

open scoped BigOperators
open AgnosticImitate.Reduction

theorem solution (T : ℕ) (hT : 1 ≤ T) :
    stepDelta (fun _ => 1) T ≤ (1 + Real.log T) / T ∧
    stepDelta (fun t => (t : ℝ)) T ≤ 4 / ((T : ℝ) + 1) ∧
    ∀ (w : ℕ → ℝ) (lam : ℝ), (∀ t ∈ Finset.Icc 1 T, 0 ≤ w t) → 0 < w 1 →
      (∀ t ∈ Finset.Icc 2 T, w t / prefixW w t = lam) →
      stepDelta w T = lam + (1 - lam) ^ T ∧
        (lam = Real.log T / T → stepDelta w T ≤ (1 + Real.log T) / T) := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hprefix1 (t : ℕ) : prefixW (fun _ => 1) t = t := by
    simp [prefixW, Nat.card_Icc]
  have hprefixLin (t : ℕ) :
      prefixW (fun s => (s : ℝ)) t = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
    induction t with
    | zero => simp [prefixW]
    | succ t ih =>
      have hs : prefixW (fun s => (s : ℝ)) (t+1) =
          prefixW (fun s => (s : ℝ)) t + (t+1 : ℕ) :=
        Finset.sum_Icc_succ_top (by omega) _
      rw [hs, ih]
      push_cast
      ring
  constructor
  · have heq : stepDelta (fun _ => 1) T = (harmonic T : ℝ) / T := by
      simp only [stepDelta, hprefix1, one_pow, harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast, Finset.sum_div, div_mul_eq_div_div, one_div]
    rw [heq]
    exact div_le_div_of_nonneg_right (harmonic_le_one_add_log T) hTp.le
  constructor
  · calc
      stepDelta (fun t => (t : ℝ)) T ≤ ∑ t ∈ Finset.Icc 1 T,
          (4 : ℝ) / ((T : ℝ) * ((T : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro t ht
        have htp : (0 : ℝ) < t := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ht).1)
        simp only [hprefixLin]
        have hid : (t : ℝ)^2 / (((t : ℝ) * ((t : ℝ)+1)/2) *
            ((T : ℝ)*((T : ℝ)+1)/2)) =
            (4 / ((T : ℝ)*((T : ℝ)+1))) * ((t : ℝ)/((t : ℝ)+1)) := by
          field_simp
          <;> ring
        rw [hid]
        have hh : (t : ℝ) / ((t : ℝ)+1) ≤ 1 := by
          apply (div_le_iff₀ (by positivity)).2
          linarith
        exact mul_le_of_le_one_right (by positivity) hh
      _ = 4 / ((T : ℝ)+1) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp
        <;> ring
  · intro w lam hw hw1 hlam
    have hWp (k : ℕ) (hk : 1 ≤ k) (hkT : k ≤ T) : 0 < prefixW w k := by
      apply lt_of_lt_of_le hw1
      apply Finset.single_le_sum
      · intro i hi
        exact hw i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          (Finset.mem_Icc.mp hi).2.trans hkT⟩)
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    have hnum (k : ℕ) : 1 ≤ k → k ≤ T →
        (∑ t ∈ Finset.Icc 1 k, w t ^ 2 / prefixW w t) =
        prefixW w k * (lam + (1-lam)^k) := by
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk hkT
        by_cases hk0 : k = 0
        · subst k
          simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
            prefixW, pow_one]
          field_simp
          <;> ring
        · have hkp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hkn : prefixW w (k+1) ≠ 0 := (hWp (k+1) hk hkT).ne'
          have hs : prefixW w (k+1) = prefixW w k + w (k+1) :=
            Finset.sum_Icc_succ_top (by omega) _
          have hr : w (k+1) = lam * prefixW w (k+1) :=
            (div_eq_iff hkn).mp (hlam (k+1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩))
          have hp : prefixW w k = (1-lam) * prefixW w (k+1) := by linarith
          rw [Finset.sum_Icc_succ_top (by omega), ih hkp (by omega), hp, hr, pow_succ]
          field_simp
          <;> ring
    have hresult : stepDelta w T = lam + (1-lam)^T := by
      unfold stepDelta
      simp only [div_mul_eq_div_div, ← Finset.sum_div]
      rw [hnum T hT le_rfl]
      field_simp [(hWp T hT le_rfl).ne']
    refine ⟨hresult, ?_⟩
    intro heqlam
    rw [hresult, heqlam]
    have hlog : Real.log (T : ℝ) ≤ (T : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hTp
    have hbase : 0 ≤ 1 - Real.log (T : ℝ) / T := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hTp).2
      linarith
    have hexp : 1 - Real.log (T : ℝ) / T ≤ Real.exp (-Real.log (T : ℝ) / T) := by
      have h := Real.add_one_le_exp (-Real.log (T : ℝ) / T)
      simpa only [neg_div, sub_eq_add_neg, add_comm] using h
    have hpow : (1 - Real.log (T : ℝ) / T)^T ≤ 1 / (T : ℝ) := by
      calc
        _ ≤ (Real.exp (-Real.log (T : ℝ) / T))^T :=
          pow_le_pow_left₀ hbase hexp T
        _ = Real.exp (-Real.log (T : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
        _ = 1 / (T : ℝ) := by rw [Real.exp_neg, Real.exp_log hTp, one_div]
    calc
      _ ≤ Real.log (T : ℝ) / T + 1 / (T : ℝ) := by linarith
      _ = (1 + Real.log (T : ℝ)) / T := by ring

