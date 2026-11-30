-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.latLoc_dualGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:20:28.12899+00:00
-- url     : https://prove2.me/submissions/55013920-0f1a-4473-a22d-14f75c26f6b9

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_4b.hex_c4.Thm_GlobalTheory_AdelicU_SelfDual_mem_latLoc_iff_of_frame
import Theorems.hex_1c.hex_77.Thm_GlobalTheory_AdelicU_SelfDual_dual_mul_eq_one
import Theorems.hex_15.hex_07.Thm_GlobalTheory_AdelicU_SelfDual_dual_col_mem
import Theorems.hex_33.hex_86.Thm_GlobalTheory_AdelicU_SelfDual_dual_integral
import Theorems.hex_a8.hex_ef.Thm_GlobalTheory_AdelicU_SelfDual_mem_dualLoc_iff_of_frame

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
theorem _root_.solution (hJ : J.det ≠ 0) (hL : Submodule.IsLattice E L) (v : HeightOneSpectrum (𝓞 F)) :
    latLoc F (dualGlob σ J L) v = dualLoc σ J L v := by
  obtain ⟨k, S, Φ, h1, hS, hΦ⟩ := exists_frame L hL
  ext y
  rw [mem_dualLoc_iff_of_frame h1 hS hΦ,
    mem_latLoc_iff_of_frame (dual_mul_eq_one hJ h1) (dual_col_mem hJ hΦ) (dual_integral hS)]
end GlobalTheory.AdelicU.SelfDual
