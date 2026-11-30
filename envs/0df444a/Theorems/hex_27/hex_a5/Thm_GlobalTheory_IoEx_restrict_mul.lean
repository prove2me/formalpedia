-- Prove2me | Theorems.hex_27.hex_a5.Thm_GlobalTheory_IoEx_restrict_mul
-- name    : GlobalTheory.IoEx.restrict_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:14:56.460579+00:00
-- url     : https://prove2.me/theorems/27a5ace5-a173-5ed3-9d47-312f430708df
-- title:
--   Io Ex: restrict mul
-- statement:
--   The Io Ex construction uses the restrict mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLocalValueOfQuotientAddOfCommonDenominator.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLocalValueOfQuotientAddOfCommonDenominator.lean#L29-L58

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx

theorem GlobalTheory.IoEx.restrict_mul {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') {M : ℕ} (hM : 0 < M)
    (φ χ : HahnSeries ℚ R) (C D : HahnSeries ℤ R')
    (hφ : ∀ r : ℚ, φ.coeff r ≠ 0 → (r * (M : ℚ)).den = 1) (hχ : ∀ r : ℚ, χ.coeff r ≠ 0 → (r * (M : ℚ)).den = 1)
    (hC : ∀ r : ℤ, C.coeff r = j (φ.coeff ((r : ℚ) / (M : ℚ))))
    (hD : ∀ r : ℤ, D.coeff r = j (χ.coeff ((r : ℚ) / (M : ℚ)))) (r : ℤ) :
    (C * D).coeff r = j ((φ * χ).coeff ((r : ℚ) / (M : ℚ))) := by sorry
