-- Prove2me | Theorems.hex_38.hex_0a.Thm_GlobalTheory_localization_maximalIdeal_eq_span_of_nilpotent
-- name    : GlobalTheory.localization_maximalIdeal_eq_span_of_nilpotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:28.346871+00:00
-- url     : https://prove2.me/theorems/380ad37d-f916-455c-9468-c1778709bf32
-- title:
--   Global Theory: localization maximal Ideal eq span of nilpotent
-- statement:
--   The Global Theory construction uses the localization maximal Ideal eq span of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationMaximalIdealEqSpanNilpotentArtinian.lean#L7-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationMaximalIdealEqSpanNilpotentArtinian.lean#L7-L44

import Mathlib
import Definitions.hex_b6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.localization_maximalIdeal_eq_span_of_nilpotent
    (D : Type) [CommRing D] [IsArtinianRing D] (x : D) (hx : IsNilpotent x)
    (hred : IsReduced (D ⧸ Ideal.span {x})) (P : Ideal D) [P.IsMaximal] :
    IsLocalRing.maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap D (Localization.AtPrime P) x} := by sorry
