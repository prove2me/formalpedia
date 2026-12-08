-- Prove2me | Theorems.hex_40.hex_e6.Thm_P2M_GlobalTheory_LeviChar_detPow_one__d7d34b19dcbf
-- name    : P2M_GlobalTheory_LeviChar_detPow_one__d7d34b19dcbf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:13:38.973341+00:00
-- url     : https://prove2.me/theorems/40e63ba1-0043-5662-8560-74220f1ab78c
-- title:
--   P2 M Global Theory Levi Char det Pow one  d7d34b19dcbf: P2 M Global Theory Levi Char det Pow one  d7d34b19dcbf
-- statement:
--   The P2 M Global Theory Levi Char det Pow one  d7d34b19dcbf construction uses the P2 M Global Theory Levi Char det Pow one  d7d34b19dcbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviFactorScalarsAutomorphicCharacters.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviFactorScalarsAutomorphicCharacters.lean#L31-L34

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_60.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWittTowerIntertwinesLeviWeilRepStatement
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWittDecompositionIsotropicSplitUnipotentStatement
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_31.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicIndepCovolumeMeasureStatement
import Definitions.hex_dd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGLStatement
import Definitions.hex_00.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalUnitaryActsOnThetaRestrictionSmallerStatement
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRestrictedWeilFirstFactorApplyStatement
import Definitions.hex_ff.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviFactorScalarsAutomorphicCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LeviChar
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition

theorem P2M_GlobalTheory_LeviChar_detPow_one__d7d34b19dcbf {D : D7} {r : ℕ} (n : ℕ) : GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow (1 : GL (Fin r) (AE D)) n = 1 := by sorry

alias «GlobalTheory».«LeviChar».«detPow_one'» := P2M_GlobalTheory_LeviChar_detPow_one__d7d34b19dcbf
