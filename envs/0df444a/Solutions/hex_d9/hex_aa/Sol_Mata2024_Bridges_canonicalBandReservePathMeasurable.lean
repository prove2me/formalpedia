-- Prove2me | solution 1 for Mata2024.Bridges.canonicalBandReservePathMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:10:05.220601+00:00
-- url     : https://prove2.me/submissions/6c59d554-e8b4-42ab-8abd-bb939e13c492

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (b x : ℝ) (hb : 0 < b) (p : ℝ≥0→ℝ) (hp : IsCadlag p) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let W (t : ℝ≥0) := Y t-Lst Y b t+Rst Y b t
    Measurable W ∧ ∀ t, W t∈Icc 0 b := by
  dsimp only
  let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
  let W (t : ℝ≥0) := Y t-Lst Y b t+Rst Y b t
  have hy : PathHyp Y b := Noba2021.Bridges.initialAtomPathHyp p hp x b hb
  obtain ⟨hb',L,R,hL,hR,_,_⟩ := Noba2021.Bridges.positiveWidthReflectionPath Y b hy
  have hWc (t : ℝ≥0) : ContinuousWithinAt W (Ici t) t := by
    have hL' := (L.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun (_ : ℝ≥0) hs => show (t:ℝ) ≤ _ by exact_mod_cast hs)
    have hR' := (R.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun (_ : ℝ≥0) hs => show (t:ℝ) ≤ _ by exact_mod_cast hs)
    have eY : (fun s : ℝ≥0 => Y s) = fun s => x+p s := by
      funext s
      simp only [Y,if_neg (not_lt.mpr s.coe_nonneg),Real.toNNReal_coe]
    have h1 : ContinuousWithinAt (fun s : ℝ≥0 => Y s) (Ici t) t := by
      rw [eY]
      exact continuousWithinAt_const.add (hp t).1
    have eW : W = fun v : ℝ≥0 => Y v-L v+R v := by
      funext v
      change Y (v:ℝ)-Lst Y b (v:ℝ)+Rst Y b (v:ℝ)=_
      simp only [hL,hR]
    rw [eW]
    exact (h1.sub hL').add hR'
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have H : Measurable (fun t => E (W,t)) :=
    hmE.comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ≥0 => (W,t)))
  have he : (fun t => E (W,t))=W := funext (hE W hWc)
  refine ⟨?_,fun t => hb' t⟩
  change Measurable W
  exact he ▸ H
