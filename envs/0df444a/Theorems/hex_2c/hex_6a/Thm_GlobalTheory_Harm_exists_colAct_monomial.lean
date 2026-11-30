-- Prove2me | Theorems.hex_2c.hex_6a.Thm_GlobalTheory_Harm_exists_colAct_monomial
-- name    : GlobalTheory.Harm.exists_colAct_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:01:21.043957+00:00
-- url     : https://prove2.me/theorems/2c6a0d08-bccc-5e7a-9de7-8a5c1db72ee0
-- title:
--   Harm: exists col Act monomial
-- statement:
--   The Harm construction uses the exists col Act monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L262-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L262-L310

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
variable [Fintype κ] [DecidableEq κ] [DecidableEq T]

theorem GlobalTheory.Harm.exists_colAct_monomial (t : T) (k : κ) (u : Rˣ) :
    ∃ g : T → GL κ R, ∀ (m : Var T p q κ →₀ ℕ) (c : R),
      colAct R T p q κ g (monomial m c) = ((u ^ colWeight m t k : Rˣ) : R) • monomial m c := by sorry
