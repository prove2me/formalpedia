-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_spliced_bad_marks_have_right_rational_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:35:04.125998+00:00
-- url     : https://prove2.me/submissions/ee15f33b-d80d-4ca5-835c-5430be7180db

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (V : Time → ℝ × ℝ) (L ζ : Mass) (Z : Bool)
    (X : Time → ℝ) (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hBefore : ∀ t : Time, (t : Mass) < L → (V t).2 = 0 ∧ 0 ≤ (V t).1)
    (hCem : Z = false → ∀ t : Time, L ≤ (t : Mass) → V t = (0,1))
    (hZero : Z = true → L ≠ ⊤ → V L.toNNReal = (0,0))
    (hSplice : Z = true → ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1)) :
    ∀ (t : Time) (a : Mass), ((V t).2 ≠ 0 ∨ (V t).1 < 0) → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        ((V (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (V (Real.toNNReal (q : ℝ))).1 < 0) := by
  intro t a ht ha
  have hL : L ≤ (t : Mass) := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := hBefore t h
    exact ht.elim (fun h => h h₁) (fun h => h.not_ge h₂)
  cases hz : Z
  · obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ha
    exact ⟨q,h₂,Or.inl (by rw [hCem hz _ (hL.trans h₁.le)]; exact one_ne_zero)⟩
  · have hfin : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hL
    have hLt : L < (t : Mass) := by
      by_contra! h
      have he := le_antisymm hL h
      have H : L.toNNReal = t := by rw [he,ENNReal.toNNReal_coe]
      rw [← H,hZero hz hfin] at ht
      simpa using ht
    let l := L.toNNReal
    let d := t-l
    have hlt : l < t := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hfin])
    have hd : (d : ℝ) = (t : ℝ)-(l : ℝ) := NNReal.coe_sub hlt.le
    by_cases hζ : (d : Mass) < ζ
    · have hV : V t = (X d,0) := (hSplice hz t hLt).trans (if_pos hζ)
      have hNeg : X d < 0 := by simpa [hV] using ht
      have hN := (hX d).eventually (gt_mem_nhds hNeg)
      have hA : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < a :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ha))
      obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hN
      obtain ⟨δ,hδ,hBallA⟩ := Metric.mem_nhdsWithin_iff.mp hA
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
        (show (t : ℝ) < (t : ℝ) + min ε δ by linarith [lt_min hε hδ])
      let r := Real.toNNReal (q : ℝ)
      have hr : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
      have htr : t < r := by rw [← NNReal.coe_lt_coe,hr]; exact hq
      have hDist : dist r t < min ε δ := by
        rw [NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      have hrD : dist (r-l) d = dist r t := by
        rw [NNReal.dist_eq,NNReal.dist_eq,NNReal.coe_sub (hlt.le.trans htr.le),hd]
        congr 1
        ring
      have hR : X (r-l) < 0 := hBall ⟨Metric.mem_ball.mpr (by rw [hrD]; exact hDist.trans_le (min_le_left _ _)),
        tsub_le_tsub_right htr.le _⟩
      have hra : (r : Mass) < a := hBallA ⟨Metric.mem_ball.mpr
        (hDist.trans_le (min_le_right _ _)),htr.le⟩
      refine ⟨q,hra,?_⟩
      rw [hSplice hz r (hLt.trans (ENNReal.coe_lt_coe.mpr htr))]
      by_cases h : ((r-l : Time) : Mass) < ζ
      · have hb : ((r-L.toNNReal : Time) : Mass) < ζ := h
        exact Or.inr (by simpa only [if_pos hb] using hR)
      · have hb : ¬ ((r-L.toNNReal : Time) : Mass) < ζ := h
        exact Or.inl (by simpa only [if_neg hb] using (one_ne_zero : (1:ℝ) ≠ 0))
    · obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ha
      let r := Real.toNNReal (q : ℝ)
      have htr : t ≤ r := ENNReal.coe_le_coe.mp h₁.le
      have hζ' : ¬ ((r-l : Time) : Mass) < ζ := fun h =>
        hζ ((ENNReal.coe_le_coe.mpr (tsub_le_tsub_right htr _)).trans_lt h)
      refine ⟨q,h₂,Or.inl ?_⟩
      rw [hSplice hz r (hLt.trans h₁),if_neg hζ']
      exact one_ne_zero
