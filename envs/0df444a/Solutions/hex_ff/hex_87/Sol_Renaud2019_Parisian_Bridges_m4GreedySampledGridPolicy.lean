-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4GreedySampledGridPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:43:28.857021+00:00
-- url     : https://prove2.me/submissions/88970715-480a-4040-a220-9ba32099a710

import Theorems.hex_99.hex_85.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridPayments
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A greedy deferred cumulative request sampled on any finite prefix of
an ordered stopping grid gives an actual Parisian dividend policy. The
request is allowed to depend on all information at the stopping nodes. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (g : ℕ → Ω → ℝ≥0) (hG : ∀ k, IsStoppingTime 𝓕 (fun ω => (g k ω : WithTop ℝ≥0)))
    (hg : ∀ ω, StrictMono (fun k => g k ω))
    (A : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 A)
    (hMon : ∀ ω, Monotone (fun u => A u ω)) (h0 : ∀ ω, 0 ≤ A 0 ω)
    (hArc : ∀ ω t, ContinuousWithinAt (fun u => A u ω) (Ici t) t)
    (N : ℕ) :
    let a (k : ℕ) (ω : Ω) := A (g k ω) ω
    let r (k : ℕ) (ω : Ω) := x+L.X (g k ω) ω
    let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (a 0 ω) (r 0 ω)))
      (fun k b => max b (min (a (k+1) ω) (r (k+1) ω)))
    let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin N, if g j ω < t then d j ω else 0
    IsParisianPolicy L x D ∧
    (∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin N => ENNReal.ofReal (d i ω) • Measure.dirac (g i ω:ℝ))) ∧
    (∀ i, Measurable[(hG i).measurableSpace] (d i)) ∧
    (∀ t ω, (∑ j : Fin N, if g j ω = t then d j ω else 0) ≤
      max 0 (x+L.X t ω-(∑ j : Fin N, if g j ω < t then d j ω else 0))) := by
  dsimp only
  let a (k : ℕ) (ω : Ω) := A (g k ω) ω
  let r (k : ℕ) (ω : Ω) := x+L.X (g k ω) ω
  let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (a 0 ω) (r 0 ω)))
    (fun k b => max b (min (a (k+1) ω) (r (k+1) ω)))
  let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
  let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin N, if g j ω < t then d j ω else 0
  have ha (k : ℕ) : Measurable[(hG k).measurableSpace] (a k) :=
    Bridges.m4RightContinuousStoppedSampling A hA hArc (g k) (hG k)
  have hr (k : ℕ) : Measurable[(hG k).measurableSpace] (r k) :=
    measurable_const.add (Bridges.m4RightContinuousStoppedSampling L.X L.adapted L.rightCont (g k) (hG k))
  have hHist {k j : ℕ} (h : k ≤ j) :
      (hG k).measurableSpace ≤ (hG j).measurableSpace :=
    (hG k).measurableSpace_mono (hG j) (fun ω => WithTop.coe_le_coe.mpr ((hg ω).monotone h))
  have hB (k : ℕ) : Measurable[(hG k).measurableSpace] (fun ω => B ω k) := by
    induction k with
    | zero => exact measurable_const.max ((ha 0).min (hr 0))
    | succ k ih => exact (ih.mono (hHist k.le_succ) le_rfl).max ((ha (k+1)).min (hr (k+1)))
  have hd (k : ℕ) : Measurable[(hG k).measurableSpace] (d k) := by
    by_cases h : k = 0
    · simpa only [d,if_pos h,sub_zero] using hB k
    · simp only [d,if_neg h]
      change Measurable[(hG k).measurableSpace] ((fun ω => B ω k)-(fun ω => B ω (k-1)))
      exact (hB k).sub ((hB (k-1)).mono (hHist (Nat.sub_le _ _)) le_rfl)
  have H (ω : Ω) := Bridges.m4GreedyGridPayments (fun k => a k ω) (fun k => r k ω)
    ((hMon ω).comp (hg ω).monotone) ((h0 ω).trans (hMon ω zero_le))
  have hw (t : ℝ≥0) (ω : Ω) :
      (∑ j : Fin N, if g j ω = t then d j ω else 0) ≤
        max 0 (x+L.X t ω - (∑ j : Fin N, if g j ω < t then d j ω else 0)) := by
    by_cases hey : ∃ k < N, g k ω = t
    · obtain ⟨k,hk,rfl⟩ := hey
      obtain ⟨hPrior,hAt⟩ := Bridges.m4OrderedFiniteGridSums (fun j => g j ω) (hg ω) (fun j => d j ω) N k hk
      rw [hAt,hPrior]
      exact ((H ω).1 k).2
    · have hnot (j : Fin N) : g j ω ≠ t := fun h => hey ⟨j,j.isLt,h⟩
      simp only [hnot,if_false,Finset.sum_const_zero]
      exact le_max_left _ _
  have K := Bridges.m4FiniteStoppingPaymentPolicy L x N
    (fun i ω => (g i ω:ℝ≥0∞)) (fun i => hG i) (fun i => d i)
    (fun i => hd i) (fun i ω => ((H ω).1 i).1)
    (fun t ω => by simpa only [ENNReal.coe_inj,ENNReal.coe_lt_coe] using hw t ω)
  refine ⟨?_,?_,fun i => hd i,hw⟩
  · simpa only [ENNReal.coe_lt_coe] using K.1
  · simpa only [ENNReal.coe_lt_coe,ENNReal.coe_lt_top,if_true,ENNReal.coe_toReal] using K.2
