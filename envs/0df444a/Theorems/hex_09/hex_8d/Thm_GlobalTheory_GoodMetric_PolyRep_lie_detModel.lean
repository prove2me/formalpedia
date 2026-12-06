-- Prove2me | Theorems.hex_09.hex_8d.Thm_GlobalTheory_GoodMetric_PolyRep_lie_detModel
-- name    : GlobalTheory.GoodMetric.PolyRep.lie_detModel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:12:25.794896+00:00
-- url     : https://prove2.me/theorems/098d038b-fc51-52b7-8b98-abfe2e505e99
-- title:
--   Poly Rep: lie det Model
-- statement:
--   The Poly Rep construction uses the lie det Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L113-L123

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PolyRep
variable {ι : Type} {m : ι → ℕ}

theorem GlobalTheory.GoodMetric.PolyRep.lie_detModel [Fintype ι] (τ : ι) {R : Type} [CommRing R] (A : Mat m R) (i : Fin 1) :
    (detModel m τ).lie A i i = (A τ).trace := by sorry
