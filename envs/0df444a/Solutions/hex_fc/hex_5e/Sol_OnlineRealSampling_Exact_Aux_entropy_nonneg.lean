-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.entropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:25.796211+00:00
-- url     : https://prove2.me/submissions/1b0a8aba-ab9d-41a0-867c-2903ea5c7a52

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_fc.hex_14.Thm_OnlineRealSampling_Exact_Aux_online_exact
import Theorems.hex_77.hex_2f.Thm_OnlineRealSampling_Exact_Aux_online_local
import Theorems.hex_5f.hex_f4.Thm_OnlineRealSampling_Exact_Aux_coin_cylinder

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

namespace F12EN

lemma recs_length (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω : ℕ → Bool) :
    ∀ n (st : OnlineState), onlineRun w ε orc ω n = some st → st.recs.length = n := by
  intro n
  induction n with
  | zero => intro st h; simp [onlineRun] at h; subst h; rfl
  | succ k ih =>
    intro st h
    simp only [onlineRun] at h
    rcases hk : onlineRun w ε orc ω k with _ | st0
    · rw [hk] at h; simp at h
    · rw [hk] at h
      simp only at h
      rcases hi : iteration w ε (orc (st0.recs.map (·.X))) st0.ps (fun j => ω (st0.pos + j))
        with _ | rec
      · rw [hi] at h; simp at h
      · rw [hi] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [ih st0 hk]

lemma key (n pos : ℕ) (a : ℕ → ℝ)
    (h : (1 / 2 : ℝ≥0∞) ^ pos ≤ ∏ i ∈ Finset.range n, ENNReal.ofReal (a i)) :
    ∑ i ∈ Finset.range n, lg (1 / a i) ≤ pos := by
  have hpos : ∀ i ∈ Finset.range n, 0 < a i := by
    intro i hi
    by_contra hneg
    push Not at hneg
    have : ENNReal.ofReal (a i) = 0 := ENNReal.ofReal_eq_zero.mpr hneg
    have hz : ∏ i ∈ Finset.range n, ENNReal.ofReal (a i) = 0 :=
      Finset.prod_eq_zero hi this
    rw [hz] at h
    have : (0 : ℝ≥0∞) < (1 / 2) ^ pos := by
      exact ENNReal.pow_pos (by norm_num) _
    exact absurd h (not_le.mpr this)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i hi => (hpos i hi).le)] at h
  have h2 : (1 / 2 : ℝ≥0∞) ^ pos = ENNReal.ofReal ((1 / 2 : ℝ) ^ pos) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h2, ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i hi => (hpos i hi).le)] at h
  have hprodpos : 0 < ∏ i ∈ Finset.range n, a i := Finset.prod_pos hpos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [Real.logb_prod _ _ (fun i hi => (hpos i hi).ne')] at hlog
  have hl : Real.logb 2 ((1 / 2 : ℝ) ^ pos) = -(pos : ℝ) := by
    rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hl] at hlog
  have : ∑ i ∈ Finset.range n, lg (1 / a i) = -∑ i ∈ Finset.range n, Real.logb 2 (a i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lg, one_div, Real.logb_inv]
  rw [this]; linarith

end F12EN

open F12EN in
theorem solution (w : ℕ) (ε : ℝ) {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (env : Ξ → List ℕ → CDFOracle) (hv : ∀ ξ h, (env ξ h).Valid) (n : ℕ) :
    0 ≤ entropyLoss w μ ε env n := by
  unfold entropyLoss
  apply integral_nonneg
  intro p
  show (0:ℝ) ≤ lossVar w ε env n p
  unfold lossVar
  rcases hst : onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n with _ | st
  · simp
  · simp only
    set xs := st.recs.map (fun r : IterRecord => r.X) with hxs
    have hlen : xs.length = n := by
      rw [hxs, List.length_map]; exact recs_length w ε _ p.2 n st hst
    have hsub : {ω' : ℕ → Bool | ∀ j, j < st.pos → ω' j = p.2 j} ⊆
        {ω | outputs w ε env p.1 ω n = some xs} := by
      intro ω' hω'
      have := Aux.online_local w ε (fun h => (env p.1 h).toOracleAccess) p.2 ω' n st hst hω'
      simp [outputs, this, hxs]
    have hle := measure_mono (μ := coinMeasure) hsub
    rw [Aux.coin_cylinder, (Aux.online_exact w ε Ξ env hv p.1 n).2 xs hlen] at hle
    have := key n st.pos (fun i => pmf (env p.1 (xs.take i)).F (xs.getD i 0)) hle
    unfold surprisal
    rw [hlen]
    linarith
