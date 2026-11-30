-- Prove2me | Theorems.hex_14.hex_3d.Thm_GlobalTheory_iterate_pderiv_finset_sum
-- name    : GlobalTheory.iterate_pderiv_finset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:26.282725+00:00
-- url     : https://prove2.me/theorems/143de8f3-f0e4-4168-8aae-fe4a75ba9801
-- title:
--   Global Theory: iterate pderiv finset sum
-- statement:
--   The Global Theory construction uses the iterate pderiv finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBound.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBound.lean#L20-L25

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory

theorem GlobalTheory.iterate_pderiv_finset_sum {σ ι : Type*} (i : σ) (n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (pderiv i)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (pderiv i)^[n] (f a) := by sorry
