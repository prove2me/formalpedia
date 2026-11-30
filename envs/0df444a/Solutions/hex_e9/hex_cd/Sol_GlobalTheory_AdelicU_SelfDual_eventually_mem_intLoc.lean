-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.eventually_mem_intLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:03:47.881747+00:00
-- url     : https://prove2.me/submissions/4b9ac2cc-35ad-4252-b258-612a46557e2c

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_ea.hex_b4.Thm_GlobalTheory_AdelicU_SelfDual_exists_den
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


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
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (e : E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, inclR (Fv F v) e ∈ intLoc F E v := by
  obtain ⟨N, x, -, rfl⟩ := exists_den (F := F) e
  filter_upwards [(algebraMap F (FiniteAdeleRing (𝓞 F) F) (N : F)⁻¹).2] with v hv
  have : inclR (Fv F v) ((N : F)⁻¹ • (x : E)) = algebraMap F (Fv F v) (N : F)⁻¹ ⊗ₜ[F] (x : E) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]; rfl
  rw [this]
  exact tmul_mem_intLoc hv x
end GlobalTheory.AdelicU.SelfDual
