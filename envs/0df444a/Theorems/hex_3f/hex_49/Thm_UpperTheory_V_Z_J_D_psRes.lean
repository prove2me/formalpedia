-- Prove2me | Theorems.hex_3f.hex_49.Thm_UpperTheory_V_Z_J_D_psRes
-- name    : UpperTheory.V.Z.J.D.psRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:38:11.632475+00:00
-- url     : https://prove2.me/theorems/3f496779-2cc8-5797-8f54-c89b423a28e9
-- title:
--   D: ps Res
-- statement:
--   The D construction uses the ps Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/EquivOfChar.lean#L129-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/EquivOfChar.lean#L129-L147

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Mathlib
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Definitions.hex_69.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_EquivOfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D
open GlobalTheory.SmGL.PrinProd

theorem UpperTheory.V.Z.J.D.psRes : PsRes := by sorry
