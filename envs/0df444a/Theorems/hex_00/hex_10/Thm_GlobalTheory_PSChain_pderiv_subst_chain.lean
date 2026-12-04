-- Prove2me | Theorems.hex_00.hex_10.Thm_GlobalTheory_PSChain_pderiv_subst_chain
-- name    : GlobalTheory.PSChain.pderiv_subst_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:47.726476+00:00
-- url     : https://prove2.me/theorems/00104ddd-50f7-57ac-ac7b-686b4f8dd069
-- title:
--   PSChain: pderiv subst chain
-- statement:
--   The PSChain construction uses the pderiv subst chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRule.lean#L28-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRule.lean#L28-L72

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open GlobalTheory GlobalTheory.PSChain
open scoped MvPowerSeries.WithPiTopology

theorem GlobalTheory.PSChain.pderiv_subst_chain {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ]
    (a : σ → MvPowerSeries τ R) (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) (k : τ) :
    pderiv R k (subst a f) = ∑ j, subst a (pderiv R j f) * pderiv R k (a j) := by sorry
