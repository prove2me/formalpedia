-- Prove2me | Theorems.hex_15.hex_07.Thm_GlobalTheory_AdelicU_SelfDual_dual_col_mem
-- name    : GlobalTheory.AdelicU.SelfDual.dual_col_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:53:43.711865+00:00
-- url     : https://prove2.me/theorems/1507fa7b-39b2-5d6e-a3cc-b74549817d1d
-- title:
--   Self Dual: dual col mem
-- statement:
--   The Self Dual construction uses the dual col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L238-L246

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

theorem GlobalTheory.AdelicU.SelfDual.dual_col_mem (hJ : J.det ≠ 0) (hΦ : ∀ x ∈ L, ∀ j, (Φ *ᵥ x) j ∈ (algebraMap (𝓞 E) E).range) (j : Fin k) :
    (fun i => (J⁻¹ * (Φ.map (σ : E →+* E))ᵀ) i j) ∈ dualGlob σ J L := by sorry
