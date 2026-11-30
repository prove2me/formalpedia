-- Prove2me | Theorems.hex_34.hex_d9.Thm_GlobalTheory_Harm_orbitSpan_eq_span_linearIndependent
-- name    : GlobalTheory.Harm.orbitSpan_eq_span_linearIndependent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:12.250571+00:00
-- url     : https://prove2.me/theorems/34d9cf92-43d5-44ae-a164-db1662f26182
-- title:
--   Harm: orbit Span eq span linear Independent
-- statement:
--   The Harm construction uses the orbit Span eq span linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L301-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L301-L306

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
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)

theorem GlobalTheory.Harm.orbitSpan_eq_span_linearIndependent :
    orbitSpan K h c c' = Submodule.span K
      {P | ∃ (ε : T → Fin p → Fin n → K) (φ : T → Fin q → Fin n → K),
        (∀ t, LinearIndependent K (ε t)) ∧ (∀ t, LinearIndependent K (φ t)) ∧ IsPerp ε φ ∧
        P = minorProd c c' ε φ} := by sorry
