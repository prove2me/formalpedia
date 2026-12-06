-- Prove2me | Theorems.hex_1c.hex_16.Thm_UpperTheory_V_Z_GSp4Splitting_lowIso2
-- name    : UpperTheory.V.Z.GSp4Splitting.lowIso2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:26:16.406423+00:00
-- url     : https://prove2.me/theorems/1c1609fd-b7fa-5d46-99d0-7bdf763b635a
-- title:
--   GSp4 Splitting: low Iso2
-- statement:
--   The GSp4 Splitting construction uses the low Iso2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/PartSum.lean#L82-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/PartSum.lean#L82-L116

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_6e.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DiracW
import Definitions.hex_29.hex_db.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LefData
import Definitions.hex_51.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HomSurj
import Definitions.hex_66.hex_df.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HarmDom
import Definitions.hex_df.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EntriesZero
import Definitions.hex_bf.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBoundStatement
import Definitions.hex_95.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeStable
import Definitions.hex_63.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_PartSum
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
open UpperTheory.RealTr UpperTheory.V.Z.GSp4Splitting.LowRankIsomorphism

theorem UpperTheory.V.Z.GSp4Splitting.lowIso2 :
    LowIso := by sorry
