-- Prove2me | Theorems.hex_2f.hex_29.Thm_GlobalTheory_Harm_exists_covecAct_eq_and_vecAct_eq
-- name    : GlobalTheory.Harm.exists_covecAct_eq_and_vecAct_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:02:20.487479+00:00
-- url     : https://prove2.me/theorems/2f29b82c-4548-4aaf-be99-922144c11a17
-- title:
--   Harm: exists covec Act eq and vec Act eq
-- statement:
--   The Harm construction uses the exists covec Act eq and vec Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L122-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L122-L139

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
variable [DecidableEq κ]

theorem GlobalTheory.Harm.exists_covecAct_eq_and_vecAct_eq {ε ε' : ι → κ → K} {φ φ' : ι' → κ → K}
    (hε : LinearIndependent K ε) (hε' : LinearIndependent K ε')
    (hφ : LinearIndependent K φ) (hφ' : LinearIndependent K φ')
    (h : ∀ a b, ε a ⬝ᵥ φ b = 0) (h' : ∀ a b, ε' a ⬝ᵥ φ' b = 0) :
    ∃ g : GL κ K, (∀ a, covecAct g (ε a) = ε' a) ∧ ∀ b, vecAct g (φ b) = φ' b := by sorry
