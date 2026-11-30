-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.eventually_latLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:46.846597+00:00
-- url     : https://prove2.me/submissions/07cc4266-1587-4a4f-ad65-1cd2f431d01d

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_6d.hex_10.Thm_GlobalTheory_AdelicU_SelfDual_eventually_latLoc_le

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
theorem _root_.solution (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L') :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, latLoc F L v = latLoc F L' v := by
  filter_upwards [eventually_latLoc_le (F := F) hL hL', eventually_latLoc_le (F := F) hL' hL] with v h h'
  exact le_antisymm h h'
end GlobalTheory.AdelicU.SelfDual
