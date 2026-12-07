-- Prove2me | Theorems.hex_1b.hex_28.Thm_GlobalTheory_CompanionTheory_HalfInt_tw_euler
-- name    : GlobalTheory.CompanionTheory.HalfInt.tw_euler
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:11.613941+00:00
-- url     : https://prove2.me/theorems/1b28fb77-9d98-5967-985b-92e025c9ba86
-- title:
--   Half Int: tw euler
-- statement:
--   The Half Int construction uses the tw euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L88-L100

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

theorem GlobalTheory.CompanionTheory.HalfInt.tw_euler (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - tw c n p * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (LSeries (tw c n) s) := by sorry
