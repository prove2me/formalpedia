-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyAffineTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:01.291772+00:00
-- url     : https://prove2.me/submissions/0ebd2d7c-26c6-4cd9-9405-c353388cff5a

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (a c : ℝ) :
    IsLevyProcess (fun t ω => a*X t ω+c*(t:ℝ)) P := by
  let Y (t : ℝ≥0) (ω : Ω) := a*X t ω+c*(t:ℝ)
  change IsLevyProcess Y P
  refine ⟨?_,?_,?_,?_⟩
  · funext ω; simp [Y,hX.start_zero]
  · intro n t ht
    let g (i : Fin n) (z : ℝ) := a*z+c*((t i.succ:ℝ)-(t i.castSucc:ℝ))
    have hg (i : Fin n) : Measurable (g i) := by dsimp [g]; fun_prop
    have he : (fun i : Fin n => g i ∘ increment X (t i.castSucc) (t i.succ)) =
        fun i => increment Y (t i.castSucc) (t i.succ) := by
      funext i ω
      dsimp [g,increment,Y]
      ring
    rw [← he]
    exact (hX.indep_increments n t ht).comp g hg
  · intro s t
    let g (z : ℝ) := a*z+c*(t:ℝ)
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hl : g ∘ increment X s (s+t) = increment Y s (s+t) := by
      funext ω
      simp only [Function.comp_apply,g,increment,Y,NNReal.coe_add]
      ring
    have hr : g ∘ increment X 0 t = increment Y 0 t := by
      funext ω
      simp only [Function.comp_apply,g,increment,Y,NNReal.coe_zero]
      ring
    simpa only [hl,hr] using (hX.stationary_increments s t).comp hg
  · filter_upwards [hX.cadlag_ae] with ω hω
    intro t
    have hc : Continuous (fun r : ℝ≥0 => c*(r:ℝ)) := continuous_const.mul continuous_subtype_val
    obtain ⟨l,hl⟩ := (hω t).2
    exact ⟨(continuousWithinAt_const.mul (hω t).1).add hc.continuousWithinAt,
      ⟨a*l+c*(t:ℝ),(tendsto_const_nhds.mul hl).add hc.continuousWithinAt.tendsto⟩⟩
