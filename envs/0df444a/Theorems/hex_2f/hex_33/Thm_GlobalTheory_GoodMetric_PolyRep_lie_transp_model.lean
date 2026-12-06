-- Prove2me | Theorems.hex_2f.hex_33.Thm_GlobalTheory_GoodMetric_PolyRep_lie_transp_model
-- name    : GlobalTheory.GoodMetric.PolyRep.lie_transp_model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:11:46.067494+00:00
-- url     : https://prove2.me/theorems/2f3346b5-a4e4-537e-87b1-660fd8502ff4
-- title:
--   Poly Rep: lie transp model
-- statement:
--   The Poly Rep construction uses the lie transp model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L125-L137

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

theorem GlobalTheory.GoodMetric.PolyRep.lie_transp_model [Fintype ι] (ρ : PolyRep m) {R : Type} [CommRing R] (A : Mat m R) :
    ρ.lie (fun τ => (A τ)ᵀ) = (ρ.lie A)ᵀ := by sorry
