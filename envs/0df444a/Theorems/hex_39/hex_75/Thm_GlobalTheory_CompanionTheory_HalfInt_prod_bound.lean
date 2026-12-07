-- Prove2me | Theorems.hex_39.hex_75.Thm_GlobalTheory_CompanionTheory_HalfInt_prod_bound
-- name    : GlobalTheory.CompanionTheory.HalfInt.prod_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:34.138734+00:00
-- url     : https://prove2.me/theorems/3975c0bb-760a-5bcf-935b-876c5166f8fd
-- title:
--   Half Int: prod bound
-- statement:
--   The Half Int construction uses the prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L319-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L319-L344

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

theorem GlobalTheory.CompanionTheory.HalfInt.prod_bound (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (hn : n ≠ 0) {B : ℕ}
    (hB : K0 < 2 ^ B) {s : ℂ} (hs : s ∈ HP (1 / 4)) :
    ‖∏ p ∈ n.natAbs.primeFactors, Qp c n p s‖ ≤ |(n : ℝ)| ^ (B + 1) := by sorry
