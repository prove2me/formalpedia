-- Prove2me | Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
-- name    : GlobalTheory.AdelicU.IsModerate.comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:12.635022+00:00
-- url     : https://prove2.me/theorems/38690e2c-ec3d-5fc1-9ee4-90aff7a28eee
-- title:
--   Is Moderate: comp
-- statement:
--   The Is Moderate construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L440-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L440-L446

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.AdelicU.IsModerate.comp {G G' X : Type*} [Norm X] {ht : G → ℝ≥0} {ht' : G' → ℝ≥0} {f : G → X} (h : IsModerate ht f)
    (φ : G' → G) {c : ℝ≥0} {m : ℕ} (hφ : ∀ g, ht (φ g) ≤ c * ht' g ^ m) : IsModerate ht' (f ∘ φ) := by sorry
