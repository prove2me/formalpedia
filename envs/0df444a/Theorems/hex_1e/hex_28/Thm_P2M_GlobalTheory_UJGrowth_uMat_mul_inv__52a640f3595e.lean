-- Prove2me | Theorems.hex_1e.hex_28.Thm_P2M_GlobalTheory_UJGrowth_uMat_mul_inv__52a640f3595e
-- name    : P2M_GlobalTheory_UJGrowth_uMat_mul_inv__52a640f3595e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:54.183689+00:00
-- url     : https://prove2.me/theorems/1e28a206-f919-545b-97c8-aa59457c5372
-- title:
--   P2 M Global Theory UJGrowth u Mat mul inv  52a640f3595e: P2 M Global Theory UJGrowth u Mat mul inv  52a640f3595e
-- statement:
--   The P2 M Global Theory UJGrowth u Mat mul inv  52a640f3595e construction uses the P2 M Global Theory UJGrowth u Mat mul inv  52a640f3595e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L34-L36

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped Matrix
open GlobalTheory GlobalTheory.UJGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_UJGrowth_uMat_mul_inv__52a640f3595e (g : Formalism.REAL.UJ ε) : Formalism.MainNotions.S.uMat g * Formalism.MainNotions.S.uMat g⁻¹ = 1 := by sorry

alias «GlobalTheory».«UJGrowth».«uMat_mul_inv'» := P2M_GlobalTheory_UJGrowth_uMat_mul_inv__52a640f3595e
