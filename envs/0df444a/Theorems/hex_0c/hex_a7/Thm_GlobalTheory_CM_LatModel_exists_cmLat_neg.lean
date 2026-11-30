-- Prove2me | Theorems.hex_0c.hex_a7.Thm_GlobalTheory_CM_LatModel_exists_cmLat_neg
-- name    : GlobalTheory.CM.LatModel.exists_cmLat_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:17:30.909817+00:00
-- url     : https://prove2.me/theorems/0ca7cc23-c4bb-54bf-8e49-f55c730d368b
-- title:
--   Lat Model: exists cm Lat neg
-- statement:
--   The Lat Model construction uses the exists cm Lat neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsEmptyCmLatZero.lean#L308-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsEmptyCmLatZero.lean#L308-L318

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel

theorem GlobalTheory.CM.LatModel.exists_cmLat_neg : ∃ (D : Datum host) (g : ℕ) (ty : Fin g → (CyclotomicFieldTwentyEight →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ))
    (hP : IsPeriod D ty Pe) (Z : CMLat hP 0 1), D.p = 0 ∧ D.q = 1 ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by sorry
