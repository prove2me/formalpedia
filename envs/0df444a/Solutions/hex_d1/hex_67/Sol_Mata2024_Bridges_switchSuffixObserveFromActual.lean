-- Prove2me | solution 1 for Mata2024.Bridges.switchSuffixObserveFromActual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:43.8478+00:00
-- url     : https://prove2.me/submissions/9f2dd874-ef75-4ed1-952f-fe7d437be3d4

import Theorems.hex_95.hex_41.Thm_Mata2024_Bridges_switchSuffixObservation
import Theorems.hex_dc.hex_b7.Thm_Mata2024_Bridges_switchFirstVisibleAtHold
import Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    ∃ V : ℝ≥0×U→ℝ×E, Measurable V ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,P 0 ω) = (S.X t ω,S.H t ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        V (t,P 1 ω) = (S.X (S.hold 0 ω+t) ω - S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        ContinuousWithinAt (fun s => (V (s,P 1 ω)).1) (Ici t) t) := by
  dsimp only
  obtain ⟨V,hmV,hV,hSuf⟩ := Mata2024.Bridges.switchSuffixObservation S hS i j
  have hSh : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,(fun k => (S.state (1+k+1) ω,S.hold (1+k) ω),
        fun a => S.driver (a.1+1,a.2) ω,fun a => S.mark (a.val.1+1,a.val.2.1,a.val.2.2) ω)) =
        (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω) := by
    filter_upwards [hSuf,Mata2024.Bridges.switchFirstVisibleAtHold S hS i] with ω ho hp
    intro hj t
    rw [hp.2,hj]
    exact ho hj t
  refine ⟨V,hmV,hV,hSh,?_⟩
  filter_upwards [hSh,Mata2024.Bridges.switchCadlag S hS i] with ω hs hc
  intro hj t
  simp_rw [hs hj]
  have H := ((hc (S.hold 0 ω+t)).1.comp
    (f:=fun a : ℝ≥0 => S.hold 0 ω+a)
    (continuous_const.add continuous_id).continuousWithinAt
    (fun s hs => add_le_add (le_refl (S.hold 0 ω)) (show t ≤ s from hs))).sub_const (S.X (S.hold 0 ω) ω)
  exact H
