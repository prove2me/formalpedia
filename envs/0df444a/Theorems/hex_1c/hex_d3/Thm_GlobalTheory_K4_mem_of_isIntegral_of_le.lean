-- Prove2me | Theorems.hex_1c.hex_d3.Thm_GlobalTheory_K4_mem_of_isIntegral_of_le
-- name    : GlobalTheory.K4.mem_of_isIntegral_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:06:27.813802+00:00
-- url     : https://prove2.me/theorems/1cd32a7a-4bc2-427e-9c23-754b514ced6e
-- title:
--   K4: mem of is Integral of le
-- statement:
--   The K4 construction uses the mem of is Integral of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfMemInvMem.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfMemInvMem.lean#L28-L38

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_47.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldPropertiesStatement
import Definitions.hex_4d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatioStatement
import Definitions.hex_5a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfMemInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
open GlobalTheory GlobalTheory.K4

theorem GlobalTheory.K4.mem_of_isIntegral_of_le {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (B : ValuationSubring Ω)
    (hB : ∀ p : R, algebraMap R Ω p ∈ B) {x : Ω} (hx : IsIntegral R x) : x ∈ B := by sorry
