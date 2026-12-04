-- Prove2me | Theorems.hex_24.hex_35.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_unitsIncl
-- name    : GroundTheory.ProfCoh.IdeleLimit.diag_unitsIncl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:41.638999+00:00
-- url     : https://prove2.me/theorems/2435722a-7829-5696-9214-31ec2c478548
-- title:
--   Idele Limit: diag units Incl
-- statement:
--   The Idele Limit construction uses the diag units Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L81-L82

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

theorem GroundTheory.ProfCoh.IdeleLimit.diag_unitsIncl (F : FiniteSubfield) (u : F.1ˣ) : diag (unitsIncl F u) = diagOf F u := by sorry
