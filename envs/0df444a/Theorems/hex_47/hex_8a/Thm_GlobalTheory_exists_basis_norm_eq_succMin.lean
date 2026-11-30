-- Prove2me | Theorems.hex_47.hex_8a.Thm_GlobalTheory_exists_basis_norm_eq_succMin
-- name    : GlobalTheory.exists_basis_norm_eq_succMin
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:51:12.867427+00:00
-- url     : https://prove2.me/theorems/478ac36f-223c-40ab-adcf-9c8456ea0d56
-- title:
--   Global Theory: exists basis norm eq succ Min
-- statement:
--   The Global Theory construction uses the exists basis norm eq succ Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsLinearIndependentSqrtEqSuccMinQuad.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsLinearIndependentSqrtEqSuccMinQuad.lean#L110-L119

import Mathlib
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_5d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsLinearIndependentSqrtEqSuccMinQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
open GlobalTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E} {n : ℕ}
variable [FiniteDimensional ℝ E] [DiscreteTopology L]
variable (L) [IsZLattice ℝ L]

theorem GlobalTheory.exists_basis_norm_eq_succMin :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ j, b j ∈ L) ∧
      ∀ j : Fin (finrank ℝ E), ‖b j‖ = succMin L (j + 1) := by sorry
