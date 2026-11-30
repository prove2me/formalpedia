-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.eventually_isSelfDualAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:10.534032+00:00
-- url     : https://prove2.me/submissions/19aebec0-c06c-4069-a935-a28f589f93c1

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_92.hex_86.Thm_GlobalTheory_AdelicU_SelfDual_isLattice_dualGlob
import Theorems.hex_f3.hex_8c.Thm_GlobalTheory_AdelicU_SelfDual_latLoc_dualGlob
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_AdelicU_SelfDual_eventually_latLoc_eq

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
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (hJ : J.det ≠ 0) (hL : Submodule.IsLattice E L) :
    ∀ᶠ v in Filter.cofinite, IsSelfDualAt σ J L v := by
  filter_upwards [eventually_latLoc_eq (F := F) hL (isLattice_dualGlob (σ := σ) hJ hL)] with v hv
  exact hv.trans (latLoc_dualGlob hJ hL v)
end GlobalTheory.AdelicU.SelfDual
