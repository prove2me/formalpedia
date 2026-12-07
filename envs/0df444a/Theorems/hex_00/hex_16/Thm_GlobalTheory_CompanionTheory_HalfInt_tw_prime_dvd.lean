-- Prove2me | Theorems.hex_00.hex_16.Thm_GlobalTheory_CompanionTheory_HalfInt_tw_prime_dvd
-- name    : GlobalTheory.CompanionTheory.HalfInt.tw_prime_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:21.456559+00:00
-- url     : https://prove2.me/theorems/0016d734-bef0-509a-bc82-15f5ab61a90f
-- title:
--   Half Int: tw prime dvd
-- statement:
--   The Half Int construction uses the tw prime dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L161-L171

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

theorem GlobalTheory.CompanionTheory.HalfInt.tw_prime_dvd (c : DirichletCharacter ℂ M) {n : ℤ} {p : ℕ} (hp : p.Prime) (hn : (p : ℤ) ∣ n) :
    tw c n p = 0 := by sorry
