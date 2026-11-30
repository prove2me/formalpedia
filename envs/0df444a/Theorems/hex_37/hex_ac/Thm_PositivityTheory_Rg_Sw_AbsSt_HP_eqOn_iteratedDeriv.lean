-- Prove2me | Theorems.hex_37.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_eqOn_iteratedDeriv
-- name    : PositivityTheory.Rg.Sw.AbsSt.HP.eqOn_iteratedDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:16.362877+00:00
-- url     : https://prove2.me/theorems/37ac9f97-fd5d-54cd-9910-7ab45fcc755a
-- title:
--   HP: eq On iterated Deriv
-- statement:
--   The HP construction uses the eq On iterated Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L69-L77

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.HP
variable {X : Type} [TopologicalSpace X]

theorem PositivityTheory.Rg.Sw.AbsSt.HP.eqOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (h : EqOn f g U) :
    ∀ r : ℕ, EqOn (iteratedDeriv r f) (iteratedDeriv r g) U := by sorry
