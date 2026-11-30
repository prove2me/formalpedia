-- Prove2me | solution 1 for LiCriterion.tendsto_norm_inv_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:01:16.076802+00:00
-- url     : https://prove2.me/submissions/31455a6c-1d57-4e57-bf75-48a41c84c700

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (z0 : ℂ) : Tendsto (fun z : ℂ => ‖(z - z0)⁻¹‖) (𝓝[≠] z0) atTop := by
  have hinv0 : Tendsto (fun x : ℂ => ‖x⁻¹‖) (𝓝[≠] (0 : ℂ)) atTop :=
    (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ))
  have hsub : Tendsto (fun z : ℂ => z - z0) (𝓝[≠] z0) (𝓝[≠] (0 : ℂ)) := by
    refine (tendsto_nhdsWithin_iff (α := ℂ) (β := ℂ) (a := (0 : ℂ)) (l := (𝓝[≠] z0))
      (s := {w : ℂ | w ≠ (0 : ℂ)}) (f := fun z : ℂ => z - z0)).2 ?_
    constructor
    · have : Tendsto (fun z : ℂ => z - z0) (𝓝 z0) (𝓝 (0 : ℂ)) := by
        simpa using
          (tendsto_id.sub (tendsto_const_nhds : Tendsto (fun _ : ℂ => z0) (𝓝 z0) (𝓝 z0)))
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · have : ∀ᶠ z in 𝓝[≠] z0, z ≠ z0 :=
        (self_mem_nhdsWithin : {z : ℂ | z ≠ z0} ∈ 𝓝[{z : ℂ | z ≠ z0}] z0)
      exact this.mono (fun z hz => sub_ne_zero.mpr hz)
  simpa [Function.comp_def] using hinv0.comp hsub
end LiCriterion
