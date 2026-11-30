-- Prove2me | Theorems.hex_1e.hex_2f.Thm_GlobalTheory_continuousOn_coords_of_linearIndependent
-- name    : GlobalTheory.continuousOn_coords_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:42.644058+00:00
-- url     : https://prove2.me/theorems/1e2f57db-5cd1-4ae2-ac12-ef009de9c274
-- title:
--   Global Theory: continuous On coords of linear Independent
-- statement:
--   The Global Theory construction uses the continuous On coords of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnCoordsOfLinearIndependent.lean#L31-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnCoordsOfLinearIndependent.lean#L31-L71

import Mathlib
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open Matrix

theorem GlobalTheory.continuousOn_coords_of_linearIndependent :
    ∀ (g m : ℕ) (U : Set ℂ) (μ : ℂ → Fin m → Fin g → ℂ) (v : ℂ → Fin g → ℂ) (c : ℂ → Fin m → ℝ),
      ContinuousOn μ U → ContinuousOn v U → (∀ s ∈ U, LinearIndependent ℝ (μ s)) →
      (∀ s ∈ U, v s = ∑ i, c s i • μ s i) → ContinuousOn c U := by sorry
