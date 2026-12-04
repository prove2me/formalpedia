-- Prove2me | Theorems.hex_45.hex_2e.Thm_GlobalTheory_GLq_GGNorm_wh_gg
-- name    : GlobalTheory.GLq.GGNorm.wh_gg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:38:54.384995+00:00
-- url     : https://prove2.me/theorems/452e7f8c-8bcc-507f-9fd2-f5fde0f536e6
-- title:
--   GGNorm: wh gg
-- statement:
--   The GGNorm construction uses the wh gg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean#L80-L86

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
import Definitions.hex_52.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GGNorm
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GGNorm.wh_gg (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (n : ℕ) (hn : 0 < n) :
    wh ψ (gg ψ n) = (g : ℂ) ^ n - (g : ℂ) ^ (n - 1) := by sorry
