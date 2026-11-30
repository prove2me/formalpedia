-- Prove2me | Theorems.hex_42.hex_2e.Thm_GlobalTheory_HodgeDomain_le_eigLo_iff
-- name    : GlobalTheory.HodgeDomain.le_eigLo_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:30.643928+00:00
-- url     : https://prove2.me/theorems/422e2c60-56e3-5486-85b6-8766dc4cd2c3
-- title:
--   Hodge Domain: le eig Lo iff
-- statement:
--   The Hodge Domain construction uses the le eig Lo iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L123-L138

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
variable {h h0 : ι → Matrix n n ℂ}

theorem GlobalTheory.HodgeDomain.le_eigLo_iff [Nonempty ι] [Nonempty n] (hh : ∀ τ, (h τ).PosDef) (hh0 : ∀ τ, (h0 τ).PosDef) (c : ℝ) :
    c ≤ eigLo h h0 ↔ ∀ v, c * nsq h0 v ≤ nsq h v := by sorry
