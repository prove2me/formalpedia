-- Prove2me | Theorems.hex_1a.hex_50.Thm_GlobalTheory_FlagHook_pderiv_prod_of_const
-- name    : GlobalTheory.FlagHook.pderiv_prod_of_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:06.187409+00:00
-- url     : https://prove2.me/theorems/1a505b34-0d54-51d2-9f0f-cf68c67d4fb7
-- title:
--   Flag Hook: pderiv prod of const
-- statement:
--   The Flag Hook construction uses the pderiv prod of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L20-L31

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook

theorem GlobalTheory.FlagHook.pderiv_prod_of_const {σ κ : Type} [DecidableEq κ] (i : σ) (S : Finset κ)
    (f : κ → MvPolynomial σ ℝ) (e : κ → ℝ) (he : ∀ k, pderiv i (f k) = C (e k)) :
    pderiv i (∏ k ∈ S, f k) = ∑ k ∈ S, C (e k) * ∏ l ∈ S.erase k, f l := by sorry
