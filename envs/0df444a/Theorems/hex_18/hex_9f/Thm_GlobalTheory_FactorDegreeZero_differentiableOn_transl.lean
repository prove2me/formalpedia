-- Prove2me | Theorems.hex_18.hex_9f.Thm_GlobalTheory_FactorDegreeZero_differentiableOn_transl
-- name    : GlobalTheory.FactorDegreeZero.differentiableOn_transl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:38:54.617304+00:00
-- url     : https://prove2.me/theorems/189f73a8-efe0-54dc-bd75-3e3d08443910
-- title:
--   Factor Degree Zero: differentiable On transl
-- statement:
--   The Factor Degree Zero construction uses the differentiable On transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L55-L63

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.FactorDegreeZero.differentiableOn_transl {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : ∀ i j, DifferentiableOn ℂ (fun b => τ b i j) U) (x : Fl g) :
    DifferentiableOn ℂ (transl τ x) (cov U g) := by sorry
