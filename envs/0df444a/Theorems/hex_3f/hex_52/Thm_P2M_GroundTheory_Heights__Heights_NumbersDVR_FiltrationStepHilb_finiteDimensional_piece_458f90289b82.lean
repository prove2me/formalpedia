-- Prove2me | Theorems.hex_3f.hex_52.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_finiteDimensional_piece_458f90289b82
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_finiteDimensional_piece_458f90289b82
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:32:51.731179+00:00
-- url     : https://prove2.me/theorems/3f52d185-275c-4dc0-8525-d2e329e1b8b4
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Filtration Step Hilb finite Dimensional piece 458f90289b82: P2 M Ground Theory Heights  Heights Numbers DVR Filtration Step Hilb finite Dimensional piec
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Filtration Step Hilb finite Dimensional piece 458f90289b82 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Filtration Step Hilb finite Dimensional piece 458f90289b82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFiltrationStepHilb.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFiltrationStepHilb.lean#L20-L34

import Mathlib
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_26.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiltrationStepHilb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.FiltrationStepHilb
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {F : Type u} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_finiteDimensional_piece_458f90289b82 (n : K → ℕ) :
    FiniteDimensional F (weightedHomogeneousSubmodule F (blockWeight ι) n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FiltrationStepHilb».«finiteDimensional_piece» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_finiteDimensional_piece_458f90289b82
