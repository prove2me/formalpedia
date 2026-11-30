-- Prove2me | Theorems.hex_31.hex_b3.Thm_MeasureTheory_Filtration_stoppedValue_u0027__congr_p2m_ffcca479ecd3
-- name    : MeasureTheory.Filtration.stoppedValue_u0027__congr_p2m_ffcca479ecd3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:40:08.897366+00:00
-- url     : https://prove2.me/theorems/31b3b3a6-6cf4-4b2f-a381-de40c57680f5
-- title:
--   Measure Theory Filtration: stopped Value congr
-- statement:
--   The source theorem `MeasureTheory.Filtration.stoppedValue'_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedValue.lean#L79-L84

import Definitions.hex_2c.hex_40.Def_BrownianMotion_Auxiliary_StoppedValue_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Stopped value of a stochastic process

In mathlib, given a stochastic process `X : ι → Ω → E` and `τ : Ω → WithTop ι` a stopping time,
we define `stoppedValue X τ ω` as `X (τ ω)` if `τ ω ≠ ⊤`, and an arbitrary value otherwise.
This is not well suited in a number of context where `X` converges almost surely at infinity,
and we would expect the stopped value to be equal to the limit random variable when `τ ω = ⊤`
(this is for example true if `X` is a uniformly integrable martingale).

This limit process is always defined in mathlib as `𝓕.limitProcess X P`, with a default value
when it does not make sense. In this file we define `𝓕.stoppedValue' X τ P ω` to be equal
to `X (τ ω)` if `τ ω ≠ ⊤`, and `𝓕.limitProcess X P ω` otherwise.

-/

public section

open MeasureTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

open MeasureTheory.Filtration

section Def

/-! ### Definition of the stopped value -/

variable [TopologicalSpace E] [Zero E] [Preorder ι] {𝓕 : Filtration ι mΩ}

end Def

@[gcongr]
theorem MeasureTheory.Filtration.stoppedValue_u0027__congr_p2m_ffcca479ecd3 [TopologicalSpace E] [Zero E] [T2Space E] [LinearOrder ι]
    {𝓕 : Filtration ι mΩ} (h : X ≡ᵐ[P] Y) :
    𝓕.stoppedValue' X τ P =ᵐ[P] 𝓕.stoppedValue' Y τ P := by sorry
