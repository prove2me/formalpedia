-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMContinuation.timeShiftInitialTraceM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:10.527769+00:00
-- url     : https://prove2.me/submissions/4f0ad647-c58d-4955-abe2-2183063e3819

import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_a8.hex_9c.Def_Chemotaxis_Paper2_IntervalDuhamelIntegrability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    InitialTrace intervalDomainM (u τ) (fun t x => u (t + τ) x) := by
  intro ε hε
  have hcont : ContinuousOn
      (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Set.Ioo 0 T ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.2.2).1
  have hτmem : τ ∈ Set.Ioo (0 : ℝ) T := ⟨hτ0, hτT⟩
  obtain ⟨nbhd, hnbhd_mem, hnbhd⟩ :=
    IsCompact.mem_uniformity_of_prod (k := Set.Icc (0 : ℝ) 1) isCompact_Icc
      hcont hτmem (Metric.dist_mem_uniformity hε)
  rw [Metric.mem_nhdsWithin_iff] at hnbhd_mem
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := hnbhd_mem
  have hTτ : 0 < T - τ := by linarith
  refine ⟨min (δ₀ / 2) ((T - τ) / 2), by positivity, ?_⟩
  intro t ht0 htδ
  have htδ₀ : t < δ₀ := by
    have := lt_of_lt_of_le htδ (min_le_left _ _)
    linarith
  have htTτ : t < T - τ := by
    have := lt_of_lt_of_le htδ (min_le_right _ _)
    linarith
  have htτmem : t + τ ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hdist : dist (t + τ) τ < δ₀ := by
    rw [Real.dist_eq]
    ring_nf
    rw [abs_of_pos ht0]
    exact htδ₀
  have htτnbhd : t + τ ∈ nbhd :=
    hδ₀sub ⟨Metric.mem_ball.mpr hdist, htτmem⟩
  have hpt : ∀ x : intervalDomainPoint,
      |u (t + τ) x - u τ x| < ε := by
    intro x
    have hmem := hnbhd (t + τ) htτnbhd x.1 x.2
    have h1 : intervalDomainLift (u (t + τ)) x.1 = u (t + τ) x := by
      simp [intervalDomainLift]
    have h2 : intervalDomainLift (u τ) x.1 = u τ x := by
      simp [intervalDomainLift]
    simp only [Set.mem_ofPred_eq] at hmem
    rw [h1, h2, Real.dist_eq] at hmem
    exact hmem
  change intervalDomainSupNorm (fun x => u (t + τ) x - u τ x) < ε
  unfold intervalDomainSupNorm
  have : Nonempty intervalDomainPoint :=
    ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont_t : Continuous (u (t + τ)) := by
    have hc := Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
      hsol htτmem
    have hcomp := hc.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hcont_τ : Continuous (u τ) := by
    have hc := Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
      hsol hτmem
    have hcomp := hc.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hfcont : Continuous
      (fun x : intervalDomainPoint => |u (t + τ) x - u τ x|) :=
    (hcont_t.sub hcont_τ).abs
  have hrange_ne :
      (Set.range (fun x : intervalDomainPoint =>
        |u (t + τ) x - u τ x|)).Nonempty := Set.range_nonempty _
  have hrange_bdd : BddAbove
      (Set.range (fun x : intervalDomainPoint =>
        |u (t + τ) x - u τ x|)) :=
    ⟨ε, fun _ ⟨x, hx⟩ => hx ▸ (hpt x).le⟩
  have hrange_closed : IsClosed
      (Set.range (fun x : intervalDomainPoint =>
        |u (t + τ) x - u τ x|)) :=
    (isCompact_range hfcont).isClosed
  obtain ⟨xmax, hxmax⟩ :=
    Set.mem_range.mp (hrange_closed.csSup_mem hrange_ne hrange_bdd)
  rw [← hxmax]
  exact hpt xmax
