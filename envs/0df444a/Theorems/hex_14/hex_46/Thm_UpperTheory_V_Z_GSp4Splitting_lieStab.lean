-- Prove2me | Theorems.hex_14.hex_46.Thm_UpperTheory_V_Z_GSp4Splitting_lieStab
-- name    : UpperTheory.V.Z.GSp4Splitting.lieStab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:29.442483+00:00
-- url     : https://prove2.me/theorems/1446190a-c861-58e7-abd3-159e107009db
-- title:
--   GSp4 Splitting: lie Stab
-- statement:
--   The GSp4 Splitting construction uses the lie Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LieStab.lean#L67-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LieStab.lean#L67-L121

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_95.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SkewExp
import Definitions.hex_2a.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LieStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
noncomputable section
open UpperTheory.V.Z.GSp4Splitting.LieStabilizer

theorem UpperTheory.V.Z.GSp4Splitting.lieStab :
    LieStab := by sorry
