-- Prove2me | solution 1 for Mata2024.Bridges.switchStoppedCashBelowTotal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:51:59.625639+00:00
-- url     : https://prove2.me/submissions/33921dcf-443e-4490-9754-a2b7525a0509

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) :
    stoppedNPV (S.Pmap i) (S.q i) A (S.hold 0) ≤ switchNPV S i A := by
  obtain ⟨_, _, _, _, _, _, hae, -⟩ := hS
  have h := hae i
  unfold stoppedNPV switchNPV
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  obtain ⟨hst, hpos, -, hH⟩ := hω
  have hseg : ∀ u : ℝ≥0, (u : ℝ) < S.hold 0 ω → segmentIndex S u ω = 0 := by
    intro u hu
    unfold segmentIndex
    have : {n : ℕ | epoch S n ω ≤ u} = {0} := by
      ext n
      simp only [mem_setOf_eq, mem_singleton_iff]
      constructor
      · intro hn
        by_contra hne
        have h1 : epoch S 1 ω ≤ epoch S n ω := by
          unfold epoch
          exact Finset.sum_le_sum_of_subset (by
            intro x hx; simp at hx ⊢; omega)
        have h2 : epoch S 1 ω = S.hold 0 ω := by simp [epoch]
        have h3 : S.hold 0 ω ≤ u := h2 ▸ h1.trans hn
        have : (S.hold 0 ω : ℝ) ≤ u := by exact_mod_cast h3
        linarith
      · rintro rfl; simp [epoch]
    rw [this]; simp
  have hHi : ∀ u : ℝ, 0 ≤ u → u < S.hold 0 ω → S.H u.toNNReal ω = i := by
    intro u hu0 hu
    rw [(hH u.toNNReal).1, hseg _ (by rwa [Real.coe_toNNReal _ hu0]), hst]
  calc ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω : ℝ), ENNReal.ofReal (Real.exp (-S.q i * t)) ∂(pathMeasure (fun s => A s ω))
      = ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω : ℝ), ENNReal.ofReal (discount S t.toNNReal ω) ∂(pathMeasure (fun s => A s ω)) := by
        refine setLIntegral_congr_fun measurableSet_Ico ?_
        intro t ht
        show ENNReal.ofReal (Real.exp (-S.q i * t)) = ENNReal.ofReal (discount S t.toNNReal ω)
        unfold discount
        have : ∫ u in (0 : ℝ)..(t.toNNReal : ℝ), S.q (S.H u.toNNReal ω) = S.q i * t := by
          rw [Real.coe_toNNReal _ ht.1]
          have : ∫ u in (0 : ℝ)..t, S.q (S.H u.toNNReal ω) = ∫ u in (0 : ℝ)..t, S.q i := by
            refine intervalIntegral.integral_congr ?_
            intro u hu
            rw [Set.uIcc_of_le ht.1] at hu
            simp only
            rw [hHi u hu.1 (lt_of_le_of_lt hu.2 ht.2)]
          rw [this]; simp [mul_comm]
        rw [this]
        congr 2
        ring
    _ ≤ _ := setLIntegral_le_lintegral _ _
