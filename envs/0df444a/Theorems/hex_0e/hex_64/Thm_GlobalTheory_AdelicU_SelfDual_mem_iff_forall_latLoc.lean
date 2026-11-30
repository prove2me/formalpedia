-- Prove2me | Theorems.hex_0e.hex_64.Thm_GlobalTheory_AdelicU_SelfDual_mem_iff_forall_latLoc
-- name    : GlobalTheory.AdelicU.SelfDual.mem_iff_forall_latLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:32.897045+00:00
-- url     : https://prove2.me/theorems/0e6423bd-6d68-55b2-a932-85b954794dfd
-- title:
--   Self Dual: mem iff forall lat Loc
-- statement:
--   The Self Dual construction uses the mem iff forall lat Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L311-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L311-L317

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

theorem GlobalTheory.AdelicU.SelfDual.mem_iff_forall_latLoc (hL : Submodule.IsLattice E L) (y : Fin n → E) :
    y ∈ L ↔ ∀ v : HeightOneSpectrum (𝓞 F), (fun i => inclR (Fv F v) (y i)) ∈ latLoc F L v := by sorry
