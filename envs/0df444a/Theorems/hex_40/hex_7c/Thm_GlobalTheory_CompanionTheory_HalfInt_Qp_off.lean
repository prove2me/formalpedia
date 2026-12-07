-- Prove2me | Theorems.hex_40.hex_7c.Thm_GlobalTheory_CompanionTheory_HalfInt_Qp_off
-- name    : GlobalTheory.CompanionTheory.HalfInt.Qp_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:44.394391+00:00
-- url     : https://prove2.me/theorems/407cb8c6-b6bf-5d5b-9fef-149bfb404b30
-- title:
--   Half Int: Qp off
-- statement:
--   The Half Int construction uses the Qp off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L173-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L173-L207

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

theorem GlobalTheory.CompanionTheory.HalfInt.Qp_off (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} {p : ℕ} (hp : p.Prime)
    (hpn : ¬ (p : ℤ) ∣ n) {s : ℂ} (hs : 0 < s.re) :
    Qp c n p s = (1 - tw c n p * (p : ℂ) ^ (-s))⁻¹ := by sorry
