-- Prove2me | Theorems.hex_1c.hex_77.Thm_GlobalTheory_AdelicU_SelfDual_dual_mul_eq_one
-- name    : GlobalTheory.AdelicU.SelfDual.dual_mul_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:53:43.801138+00:00
-- url     : https://prove2.me/theorems/1c77b63f-dc63-54ca-811c-7fd8fb13468f
-- title:
--   Self Dual: dual mul eq one
-- statement:
--   The Self Dual construction uses the dual mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L231-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L231-L235

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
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

theorem GlobalTheory.AdelicU.SelfDual.dual_mul_eq_one (hJ : J.det ≠ 0) (h1 : S * Φ = 1) :
    (J⁻¹ * (Φ.map (σ : E →+* E))ᵀ) * ((S.map (σ : E →+* E))ᵀ * J) = 1 := by sorry
