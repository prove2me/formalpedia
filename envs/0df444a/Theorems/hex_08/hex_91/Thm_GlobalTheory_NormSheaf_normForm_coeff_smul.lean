-- Prove2me | Theorems.hex_08.hex_91.Thm_GlobalTheory_NormSheaf_normForm_coeff_smul
-- name    : GlobalTheory.NormSheaf.normForm_coeff_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T19:40:55.223262+00:00
-- url     : https://prove2.me/theorems/08912af4-60d7-4ff4-aad9-54ee767f769a
-- title:
--   Norm Sheaf: norm Form coeff smul
-- statement:
--   The Norm Sheaf construction uses the norm Form coeff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFormCoefficientIdealMapLocalizationAway.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFormCoefficientIdealMapLocalizationAway.lean#L9-L26

import Mathlib
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_12.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIdeal
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIdeal
import Definitions.hex_9e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFormCoefficientIdealMapLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.NormSheaf

theorem GlobalTheory.NormSheaf.normForm_coeff_smul (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {m : ℕ}
    (y : Fin m → L) (c : K) (s : Fin m →₀ ℕ) :
    (normForm K L (fun i => algebraMap K L c * y i)).coeff s =
      c ^ Module.finrank K L * (normForm K L y).coeff s := by sorry
