-- Prove2me | Theorems.hex_06.hex_00.Thm_GlobalTheory_AdelicU_SelfDual_map_mulVec_inclR
-- name    : GlobalTheory.AdelicU.SelfDual.map_mulVec_inclR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:28.630988+00:00
-- url     : https://prove2.me/theorems/0600ebc3-6579-5a71-8868-7bc3f20eae8d
-- title:
--   Self Dual: map mul Vec incl R
-- statement:
--   The Self Dual construction uses the map mul Vec incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L307-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L307-L309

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
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.AdelicU.SelfDual.map_mulVec_inclR (R : Type) [CommRing R] [Algebra F R] {k : ℕ} (Φ : Matrix (Fin k) (Fin n) E) (y : Fin n → E)
    (j : Fin k) : (Φ.map (inclR (F := F) R) *ᵥ fun i => inclR R (y i)) j = inclR R ((Φ *ᵥ y) j) := by sorry
