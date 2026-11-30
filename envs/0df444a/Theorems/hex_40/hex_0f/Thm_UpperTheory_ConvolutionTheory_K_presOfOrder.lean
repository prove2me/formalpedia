-- Prove2me | Theorems.hex_40.hex_0f.Thm_UpperTheory_ConvolutionTheory_K_presOfOrder
-- name    : UpperTheory.ConvolutionTheory.K.presOfOrder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:48.401055+00:00
-- url     : https://prove2.me/theorems/400f86bb-1b5d-4883-a7e7-b60cd7e68e21
-- title:
--   K: pres Of Order
-- statement:
--   The K construction uses the pres Of Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/PresOfOrder.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/PresOfOrder.lean#L5-L32

import Mathlib
import Definitions.hex_1d.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_PresOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.ConvolutionTheory.K.presOfOrder :
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃ₜ* G) (m : ℕ),
      0 < m → (∀ g, (⇑e)^[m] g = g) → MeasurePreserving e μ μ := by sorry
