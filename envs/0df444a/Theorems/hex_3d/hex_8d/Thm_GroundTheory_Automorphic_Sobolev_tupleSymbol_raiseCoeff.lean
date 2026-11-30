-- Prove2me | Theorems.hex_3d.hex_8d.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_raiseCoeff
-- name    : GroundTheory.Automorphic.Sobolev.tupleSymbol_raiseCoeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:45:00.413661+00:00
-- url     : https://prove2.me/theorems/3d8d60ab-f81c-5384-bc35-03cce3f0ac37
-- title:
--   Sobolev: tuple Symbol raise Coeff
-- statement:
--   The Sobolev construction uses the tuple Symbol raise Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L101-L103

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.tupleSymbol_raiseCoeff (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (x ξ : 𝔼) :
    tupleSymbol m (raiseCoeff m a) x ξ = tupleSymbol m a x ξ := by sorry
