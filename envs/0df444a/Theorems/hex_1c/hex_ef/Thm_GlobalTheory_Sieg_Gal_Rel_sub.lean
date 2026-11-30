-- Prove2me | Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Sieg_Gal_Rel_sub
-- name    : GlobalTheory.Sieg.Gal.Rel.sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:43:25.880821+00:00
-- url     : https://prove2.me/theorems/1cef12a0-0b37-4c6f-a475-0cd6edc023bc
-- title:
--   Rel: sub
-- statement:
--   The Rel construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitCoeffGaloisLevel.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitCoeffGaloisLevel.lean#L96-L99

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}

theorem GlobalTheory.Sieg.Gal.Rel.sub (hf : Rel σ h f f') (hg : Rel σ h g g') : Rel σ h (fun τ => f τ - g τ) fun τ => f' τ - g' τ := by sorry
