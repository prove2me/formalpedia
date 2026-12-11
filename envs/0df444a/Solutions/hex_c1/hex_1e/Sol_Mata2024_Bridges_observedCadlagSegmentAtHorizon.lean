-- Prove2me | solution 1 for Mata2024.Bridges.observedCadlagSegmentAtHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:41.718594+00:00
-- url     : https://prove2.me/submissions/32be55a4-6a1c-4f93-872a-511700c967ae

import Theorems.hex_bc.hex_b2.Thm_Mata2024_Bridges_observedSegmentAtHorizon
import Theorems.hex_5c.hex_a5.Thm_Mata2024_Bridges_cadlagTimeShiftCapped
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : Adapted F Z)
    (hC : ∀ ω, IsCadlag (fun t => Z t ω))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    let D (s : ℝ≥0) (ω : Ω) := Z (min t (min t (τ ω)+s)) ω-Z (min t (τ ω)) ω
    (∀ s, Measurable[F t] (D s)) ∧ (∀ ω, IsCadlag (fun u => D u ω)) ∧ ∀ ω, D 0 ω = 0 := by
  dsimp only
  let D (s : ℝ≥0) (ω : Ω) := Z (min t (min t (τ ω)+s)) ω-Z (min t (τ ω)) ω
  have H := Mata2024.Bridges.observedSegmentAtHorizon F Z hZ (fun ω s => (hC ω s).1) τ hτ t
  refine ⟨H.1,fun ω s => ?_,H.2.2⟩
  have K := Mata2024.Bridges.cadlagTimeShiftCapped (fun u => Z u ω) (hC ω) (min t (τ ω)) t s
  obtain ⟨hR,v,hL⟩ := K
  exact ⟨hR.sub_const _,v-Z (min t (τ ω)) ω,hL.sub tendsto_const_nhds⟩
