-- Prove2me | Theorems.hex_33.hex_d7.Thm_PositivityTheory_HtPt_Rb_fund_pow_inj
-- name    : PositivityTheory.HtPt.Rb.fund_pow_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:26:51.402061+00:00
-- url     : https://prove2.me/theorems/33d731ec-8f84-4ab7-8f1d-7190d5593adf
-- title:
--   Rb: fund pow inj
-- statement:
--   The Rb construction uses the fund pow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L165-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L165-L175

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial

theorem PositivityTheory.HtPt.Rb.fund_pow_inj (p : ℕ) [Fact p.Prime] {C : Type} [Field C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [CharP F p]
    (f : ℕ) (hc : Fintype.card F = p ^ f) (σ : MulChar F R)
    (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) (n m : Fin f)
    (h : σ ^ p ^ (n : ℕ) = σ ^ p ^ (m : ℕ)) : n = m := by sorry
