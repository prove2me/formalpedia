-- Prove2me | Theorems.hex_33.hex_86.Thm_GlobalTheory_AdelicU_SelfDual_dual_integral
-- name    : GlobalTheory.AdelicU.SelfDual.dual_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:53:45.079791+00:00
-- url     : https://prove2.me/theorems/338685a5-60c1-59b6-acab-b01abfddfcdb
-- title:
--   Self Dual: dual integral
-- statement:
--   The Self Dual construction uses the dual integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L249-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L249-L252

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E}
  {Φ : Matrix (Fin k) (Fin n) E}
omit [NumberField F]

theorem GlobalTheory.AdelicU.SelfDual.dual_integral (hS : ∀ j, (fun i => S i j) ∈ L) (y : Fin n → E) (hy : y ∈ dualGlob σ J L) (j : Fin k) :
    (((S.map (σ : E →+* E))ᵀ * J) *ᵥ y) j ∈ (algebraMap (𝓞 E) E).range := by sorry
