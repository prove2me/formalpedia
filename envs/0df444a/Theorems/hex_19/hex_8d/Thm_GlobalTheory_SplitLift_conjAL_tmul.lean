-- Prove2me | Theorems.hex_19.hex_8d.Thm_GlobalTheory_SplitLift_conjAL_tmul
-- name    : GlobalTheory.SplitLift.conjAL_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:34.678231+00:00
-- url     : https://prove2.me/theorems/198d6a9a-45da-551c-918c-189142fd5dd6
-- title:
--   Split Lift: conj AL tmul
-- statement:
--   The Split Lift construction uses the conj AL tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L41-L43

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.SplitLift.conjAL_tmul (x : L) (a : AFplus L) :
    conjAL L (x ⊗ₜ[L⁺] a) = IsCMField.complexConj L x ⊗ₜ[L⁺] a := by sorry
