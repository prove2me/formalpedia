-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ActualGreedyOnStoppedGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:57.560087+00:00
-- url     : https://prove2.me/submissions/851ea2fb-52fd-4c13-b971-c5259278440e

import Theorems.hex_ff.hex_87.Thm_Renaud2019_Parisian_Bridges_m4GreedySampledGridPolicy
import Theorems.hex_0d.hex_e1.Thm_Renaud2019_Parisian_Bridges_m4MaskStoppedGridPayments
import Theorems.hex_1c.hex_b8.Thm_Renaud2019_Parisian_Bridges_m4OrderedGridRunningCashBound
import Theorems.hex_80.hex_09.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridPaidLevelClock
import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false

/-- An arbitrary admissible dividend strategy can be deferred to any
finite increasing stopping grid on an event known at the nodes. Its
genuine paid-level clock equals the finite-grid cumulative crossing. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D)
    (g : ℕ → Ω → ℝ≥0) (hG : ∀ k, IsStoppingTime 𝓕 (fun ω => (g k ω : WithTop ℝ≥0)))
    (hg : ∀ ω, StrictMono (fun k => g k ω))
    (N : ℕ) (E : Set Ω) (hE : ∀ i, MeasurableSet[(hG i).measurableSpace] E) :
    let A := rightLimit D
    let R (t : ℝ≥0) (ω : Ω) := x+L.X t ω
    let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (A (g 0 ω) ω) (R (g 0 ω) ω)))
      (fun k a => max a (min (A (g (k+1) ω) ω) (R (g (k+1) ω) ω)))
    let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
    let S (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then E.indicator (d i) ω else 0
    IsParisianPolicy L x S ∧ (∀ t ω, S t ω ≤ D t ω) ∧
    (∀ ω y, 0 ≤ y →
        (⨅ (t : ℝ≥0) (_ : y < rightLimit S t ω), (t:ℝ≥0∞)) =
          if ω ∈ E then (⨅ (k : ℕ) (_ : k < N ∧ y < B ω k), (g k ω:ℝ≥0∞)) else ⊤) ∧
    (∀ i : Fin N, Measurable[(hG i).measurableSpace] (E.indicator (d i))) ∧
    ∀ i : Fin N, ∀ ω, 0 ≤ E.indicator (d i) ω := by
  dsimp only
  let A := rightLimit D
  let R (t : ℝ≥0) (ω : Ω) := x+L.X t ω
  let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (A (g 0 ω) ω) (R (g 0 ω) ω)))
    (fun k a => max a (min (A (g (k+1) ω) ω) (R (g (k+1) ω) ω)))
  let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
  let S (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then E.indicator (d i) ω else 0
  have hDa (ω : Ω) {t s : ℝ≥0} (h : t < s) : A t ω ≤ D s ω :=
    csInf_le ⟨D t ω,fun y ⟨z,hz⟩ => hz ▸ hD.1.2.1 ω z.2.le⟩ ⟨⟨s,h⟩,rfl⟩
  have hMon (ω : Ω) : Monotone (fun t => A t ω) := by
    intro s t hst
    exact le_csInf (Set.range_nonempty _) (fun z ⟨u,hu⟩ => hu ▸ hDa ω (hst.trans_lt u.2))
  have hD0 (t : ℝ≥0) (ω : Ω) : 0 ≤ D t ω := by
    rw [←hD.1.1 ω]
    exact hD.1.2.1 ω zero_le
  have h0 (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω :=
    le_csInf (Set.range_nonempty _) (fun z ⟨u,hu⟩ => hu ▸ hD0 u ω)
  have hArc (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => A s ω) (Ici t) t :=
    dividendStrategy_rightLimit_rightContinuous D hD.1 ω t
  have hFrc : 𝓕.rightCont = 𝓕 := by
    ext t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
    rfl
  have hA : Adapted 𝓕 A := by
    have H := dividendStrategy_rightLimit_adapted_rightCont D hD.1
    rw [hFrc] at H
    exact H
  have hPay (ω : Ω) := Bridges.m4GreedyGridPayments (fun k => A (g k ω) ω) (fun k => R (g k ω) ω)
    ((hMon ω).comp (hg ω).monotone) (h0 (g 0 ω) ω)
  have H := Bridges.m4GreedySampledGridPolicy L x g hG hg A hA hMon (h0 0) hArc N
  refine ⟨?_,?_,?_,?_,?_⟩
  · have K := (Bridges.m4MaskStoppedGridPayments L x N (fun i ω => (g i ω:ℝ≥0∞))
      (fun i => hG i) (fun i => d i) (fun i => H.2.2.1 i)
      (fun i ω => ((hPay ω).1 i).1) E (fun i => hE i)
      (fun t ω _ => by simpa only [ENNReal.coe_inj,ENNReal.coe_lt_coe] using H.2.2.2 t ω)).1
    change IsParisianPolicy L x S
    simpa only [ENNReal.coe_lt_coe,S] using K
  · intro t ω
    change S t ω ≤ D t ω
    by_cases hw : ω ∈ E
    · simp only [S, Set.indicator_of_mem hw]
      apply Bridges.m4OrderedGridRunningCashBound (fun k => g k ω) (hg ω) (fun k => d k ω) N t (D t ω) (hD0 t ω)
      intro k _ h
      rw [((hPay ω).2 k).1]
      exact ((hPay ω).2 k).2.trans (hDa ω h)
    · simpa [S,hw] using hD0 t ω
  · intro ω y hy
    have hd0 (i : Fin N) : 0 ≤ E.indicator (d i) ω := by
      by_cases hw : ω ∈ E
      · rw [Set.indicator_of_mem hw]
        exact ((hPay ω).1 i).1
      · rw [Set.indicator_of_notMem hw]
    have HE := (Bridges.m4FinitePaymentRightLimit N (fun i => (g i ω:ℝ≥0∞))
      (fun i => E.indicator (d i) ω) hd0).2.2.2
    have he (t : ℝ≥0) : rightLimit S t ω =
        ∑ k ∈ Finset.range N, if g k ω ≤ t then E.indicator (d k) ω else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => if g k ω ≤ t then E.indicator (d k) ω else 0)]
      simpa only [rightLimit,S,ENNReal.coe_lt_coe,ENNReal.coe_le_coe] using HE t
    change (⨅ (t : ℝ≥0) (_ : y < rightLimit S t ω), (t:ℝ≥0∞)) = _
    by_cases hw : ω ∈ E
    · simp_rw [he,Set.indicator_of_mem hw,if_pos hw]
      exact Bridges.m4FiniteGridPaidLevelClock (fun k => g k ω) (hg ω) (fun k => d k ω)
        (B ω) N (fun k => ((hPay ω).2 k).1) y hy
    · simp [he,hw,hy.not_gt]
  · intro i
    exact (H.2.2.1 i).indicator (hE i)
  · intro i ω
    change 0 ≤ E.indicator (d i) ω
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      exact ((hPay ω).1 i).1
    · rw [Set.indicator_of_notMem hw]
