-- Prove2me | Theorems.hex_11.hex_8e.Thm_GlobalTheory_Harm_exists_colAct_basePoly_eq
-- name    : GlobalTheory.Harm.exists_colAct_basePoly_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:21.145274+00:00
-- url     : https://prove2.me/theorems/118e88e2-5e27-4865-89e1-dc80f6d83825
-- title:
--   Harm: exists col Act base Poly eq
-- statement:
--   The Harm construction uses the exists col Act base Poly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L252-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L252-L257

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

theorem GlobalTheory.Harm.exists_colAct_basePoly_eq {ε : T → Fin p → Fin n → K} {φ : T → Fin q → Fin n → K}
    (hε : ∀ t, LinearIndependent K (ε t)) (hφ : ∀ t, LinearIndependent K (φ t))
    (hp : IsPerp ε φ) :
    ∃ g : T → GL (Fin n) K, colAct K T p q (Fin n) g (basePoly K h c c') = minorProd c c' ε φ := by sorry
