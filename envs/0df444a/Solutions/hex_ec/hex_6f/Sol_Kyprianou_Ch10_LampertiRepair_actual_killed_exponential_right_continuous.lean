-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_exponential_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:50:35.019029+00:00
-- url     : https://prove2.me/submissions/bb34e9e3-a7f9-4ec1-96a6-de2726dd78fe

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type*} (X : Time → Ω → ℝ)
    (hX : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (kill : Ω → Mass) (q : Time) (c : ℝ) (w : Ω) (t : Time) :
    ContinuousWithinAt (fun (s : Time) => Real.exp (-((s : ℝ)*c)) *
      (if (s : Mass) < kill w then Real.exp (-((q : ℝ)*X s w)) else 0)) (Ici t) t := by
  let L (s : Time) := if (s : Mass) < kill w then Real.exp (-((q : ℝ)*X s w)) else 0
  have hL : Tendsto L (𝓝[≥] t) (𝓝 (L t)) := by
    by_cases h : (t : Mass) < kill w
    · have hC : Tendsto (fun s : Time => (s : Mass)) (𝓝[≥] t) (𝓝 (t : Mass)) :=
        (ENNReal.continuous_coe.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hJ : ∀ᶠ (s : Time) in 𝓝[≥] t, (s : Mass) < kill w := hC.eventually_lt_const h
      rw [show L t = Real.exp (-((q : ℝ)*X t w)) from if_pos h]
      have hR : Tendsto (fun s => Real.exp (-((q : ℝ)*X s w))) (𝓝[≥] t)
          (𝓝 (Real.exp (-((q : ℝ)*X t w)))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (show Tendsto (fun s => X s w) (𝓝[≥] t) (𝓝 (X t w)) from hX w t)).neg)
      exact hR.congr' (hJ.mono fun s hs => (show L s = _ from if_pos hs).symm)
    · rw [show L t = 0 from if_neg h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(self_mem_nhdsWithin : Ici t ∈ 𝓝[≥] t)] with s hs
      exact (show L s = 0 from if_neg (fun H => h ((ENNReal.coe_le_coe.mpr hs).trans_lt H))).symm
  have hm : Continuous (fun s : Time => Real.exp (-((s : ℝ)*c))) := by fun_prop
  exact (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hL
