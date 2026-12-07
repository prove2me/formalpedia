-- Prove2me | Theorems.hex_22.hex_af.Thm_GlobalTheory_CompanionTheory_HalfInt_tw_periodic
-- name    : GlobalTheory.CompanionTheory.HalfInt.tw_periodic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:05.086977+00:00
-- url     : https://prove2.me/theorems/22af5f11-fc4c-510f-9437-110058d86994
-- title:
--   Half Int: tw periodic
-- statement:
--   The Half Int construction uses the tw periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L50-L76

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}

theorem GlobalTheory.CompanionTheory.HalfInt.tw_periodic (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (d : ℕ) :
    tw c n (d + 4 * M * n.natAbs) = tw c n d := by sorry
