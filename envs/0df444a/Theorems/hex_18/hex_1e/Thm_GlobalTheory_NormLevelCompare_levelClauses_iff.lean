-- Prove2me | Theorems.hex_18.hex_1e.Thm_GlobalTheory_NormLevelCompare_levelClauses_iff
-- name    : GlobalTheory.NormLevelCompare.levelClauses_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:14.52663+00:00
-- url     : https://prove2.me/theorems/181ebab1-3c07-598a-82e7-ee35263aa9a7
-- title:
--   Norm Level Compare: level Clauses iff
-- statement:
--   The Norm Level Compare construction uses the level Clauses iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L408-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L408-L432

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
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
include he
variable [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem GlobalTheory.NormLevelCompare.levelClauses_iff (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (ξ : E) (Λ : Submodule (𝓞 E) W) (M : ℕ)
    (I : Ideal (𝓞 E)) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.LevelClauses E ξ h Λ M I ↔
      ((∀ ν : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Afˣ, (∃ g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I,
        IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ) g ν) ↔ ν ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHatUnits) ∧
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I ⊓ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryGroup h =
        IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryPrincipal h ξ Λ M ∧
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simPrincipal h ξ Λ M ≤ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I ∧
      ∀ φ, ∃ g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryStab h Λ, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Induces Λ I g φ) := by sorry
