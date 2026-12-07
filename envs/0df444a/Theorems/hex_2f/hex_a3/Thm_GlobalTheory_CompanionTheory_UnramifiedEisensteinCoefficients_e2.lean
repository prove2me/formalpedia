-- Prove2me | Theorems.hex_2f.hex_a3.Thm_GlobalTheory_CompanionTheory_UnramifiedEisensteinCoefficients_e2
-- name    : GlobalTheory.CompanionTheory.UnramifiedEisensteinCoefficients.e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:12.1535+00:00
-- url     : https://prove2.me/theorems/2fa3a0f1-a431-5187-bc25-d9346b14166b
-- title:
--   Unramified Eisenstein Coefficients: e2
-- statement:
--   The Unramified Eisenstein Coefficients construction uses the e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Lf3.lean#L32-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Lf3.lean#L32-L143

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Definitions.hex_b7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardDivisorsSqLeTwoMulStatement
import Definitions.hex_ce.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBoundStatement
import Definitions.hex_aa.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumSquareCoefficientLocalSeriesStatement
import Definitions.hex_ee.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficientsStatement
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lf3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped LSeries.notation
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedEisensteinCoefficients

theorem GlobalTheory.CompanionTheory.UnramifiedEisensteinCoefficients.e2 : faceMap_comp_succAbove_castSucc → E2a → E2b → E2 := by sorry
