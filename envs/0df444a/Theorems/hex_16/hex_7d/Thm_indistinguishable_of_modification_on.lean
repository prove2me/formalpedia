-- Prove2me | Theorems.hex_16.hex_7d.Thm_indistinguishable_of_modification_on
-- name    : indistinguishable_of_modification_on
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:07.265239+00:00
-- url     : https://prove2.me/theorems/167dfc2c-86ee-4654-9d96-0eb4f12b0c38
-- title:
--   indistinguishable of modification on
-- statement:
--   The source theorem `indistinguishable_of_modification_on` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/StochasticProcesses.lean#L39-L52

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef



open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open TopologicalSpace in
theorem indistinguishable_of_modification_on [TopologicalSpace E] [TopologicalSpace T]
    [SeparableSpace T] [T2Space E] {U : Set T} (hU : IsOpen U)
    (hX : ∀ᵐ ω ∂P, ContinuousOn (X · ω) U) (hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) U)
    (h : ∀ t ∈ U, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t ∈ U, X t ω = Y t ω := by sorry
