-- Prove2me | Theorems.hex_38.hex_ed.Thm_GlobalTheory_ExplicitRect_logDeriv_pole
-- name    : GlobalTheory.ExplicitRect.logDeriv_pole
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:34:18.223052+00:00
-- url     : https://prove2.me/theorems/38ed9380-feed-45a3-ba5d-e5e4422cbac1
-- title:
--   Explicit Rect: log Deriv pole
-- statement:
--   The Explicit Rect construction uses the log Deriv pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AnalyticAtDslope.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AnalyticAtDslope.lean#L19-L42

import Mathlib
import Definitions.hex_0e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BdIntEqZeroOfPrimitive
import Definitions.hex_68.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompletedLFunctionNeZeroOfReNonpos
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExplicitRect

theorem GlobalTheory.ExplicitRect.logDeriv_pole {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (hn : analyticOrderAt f p ≠ ⊤) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
      deriv f s / f s = ((analyticOrderNatAt f p : ℕ) : ℂ) / (s - p) + g s := by sorry
