-- Prove2me | Theorems.hex_01.hex_e4.Thm_GlobalTheory_UnramDiscr_mem_of_isIntegral
-- name    : GlobalTheory.UnramDiscr.mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:39:23.75479+00:00
-- url     : https://prove2.me/theorems/01e4376e-671f-4f8e-97be-ec414b292ea7
-- title:
--   Unram Discr: mem of is Integral
-- statement:
--   The Unram Discr construction uses the mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L10-L14

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr
open NumberField IsDedekindDomain

theorem GlobalTheory.UnramDiscr.mem_of_isIntegral {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    {x : Ω} (hx : IsIntegral ℤ x) : x ∈ A := by sorry
