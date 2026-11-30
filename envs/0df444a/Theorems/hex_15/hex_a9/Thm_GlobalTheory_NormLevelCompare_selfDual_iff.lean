-- Prove2me | Theorems.hex_15.hex_a9.Thm_GlobalTheory_NormLevelCompare_selfDual_iff
-- name    : GlobalTheory.NormLevelCompare.selfDual_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:15.96629+00:00
-- url     : https://prove2.me/theorems/15a9a666-a8c8-5438-a0b4-6c505a4a7a6a
-- title:
--   Norm Level Compare: self Dual iff
-- statement:
--   The Norm Level Compare construction uses the self Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L578-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L578-L586

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
  [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
omit [Algebra K E] [IsScalarTower ℚ E W] [IsScalarTower (𝓞 E) E W]

theorem GlobalTheory.NormLevelCompare.selfDual_iff {h : W →ₗ[ℚ] W →ₗ[ℚ] E} (hh : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsHermitian h) {ξ : E}
    (hξ : IsCMField.complexConj E ξ = -ξ) (Λ : Submodule (𝓞 E) W) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsSelfDualLattice E (IndefiniteRowSideFullHecke.IdeleNormTraceForm.traceForm E ξ h) Λ ↔
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsSelfDualLattice (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ) Λ := by sorry
