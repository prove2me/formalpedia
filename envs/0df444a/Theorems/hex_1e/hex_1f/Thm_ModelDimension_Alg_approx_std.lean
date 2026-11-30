-- Prove2me | Theorems.hex_1e.hex_1f.Thm_ModelDimension_Alg_approx_std
-- name    : ModelDimension.Alg.approx_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:11.001093+00:00
-- url     : https://prove2.me/theorems/1e1fe12e-7b26-436b-94ac-4024f3849ccb
-- title:
--   Alg: approx std
-- statement:
--   The Alg construction uses the approx std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsAlgebraicStd.lean#L20-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsAlgebraicStd.lean#L20-L123

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg

theorem ModelDimension.Alg.approx_std {F K : Type} [Field F] [NormedField K] [Algebra F K] (hH : HenselN K) {π : K} (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (hD : Dense {x : K | IsAlgebraic F x}) {n : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra F B]
    [Algebra (MvPolynomial (Fin n) F) B] [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) B] (ψ : B →ₐ[F] K) (S : Finset B) (ε : ℝ) (hε : 0 < ε) (g : B)
    (hg : g ≠ 0) : ∃ ψ' : B →ₐ[F] K, (∀ x, IsAlgebraic F (ψ' x)) ∧ (∀ s ∈ S, ‖ψ' s - ψ s‖ < ε) ∧ ψ' g ≠ 0 := by sorry
