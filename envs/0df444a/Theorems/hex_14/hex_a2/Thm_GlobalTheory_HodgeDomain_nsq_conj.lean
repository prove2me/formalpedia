-- Prove2me | Theorems.hex_14.hex_a2.Thm_GlobalTheory_HodgeDomain_nsq_conj
-- name    : GlobalTheory.HodgeDomain.nsq_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:04:29.458987+00:00
-- url     : https://prove2.me/theorems/14a29381-f67b-55c2-8455-ae575e47bd3e
-- title:
--   Hodge Domain: nsq conj
-- statement:
--   The Hodge Domain construction uses the nsq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L41-L45

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]

theorem GlobalTheory.HodgeDomain.nsq_conj (M T : ι → Matrix n n ℂ) (v : ι → n → ℂ) :
    nsq (fun τ => (T τ)ᴴ * M τ * T τ) v = nsq M (fun τ => T τ *ᵥ v τ) := by sorry
