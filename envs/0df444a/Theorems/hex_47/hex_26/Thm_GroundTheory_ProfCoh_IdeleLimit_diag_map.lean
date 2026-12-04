-- Prove2me | Theorems.hex_47.hex_26.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_map
-- name    : GroundTheory.ProfCoh.IdeleLimit.diag_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:33.544584+00:00
-- url     : https://prove2.me/theorems/472673a4-3524-5ea9-9e4b-5c6b51fb2895
-- title:
--   Idele Limit: diag map
-- statement:
--   The Idele Limit construction uses the diag map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L92-L98

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit

theorem GroundTheory.ProfCoh.IdeleLimit.diag_map (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (a : ℚ̄ˣ) :
    diag (Units.map (σ : ℚ̄ →* ℚ̄) a) = σ • diag a := by sorry
