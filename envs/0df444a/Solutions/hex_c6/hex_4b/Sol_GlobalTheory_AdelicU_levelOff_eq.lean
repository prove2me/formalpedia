-- Prove2me | solution 1 for GlobalTheory.AdelicU.levelOff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:07.509833+00:00
-- url     : https://prove2.me/submissions/f0ddc3f4-8af8-48c7-be7f-d4441d7bad17

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_ef.hex_7a.Thm_GlobalTheory_AdelicU_mem_finAwayPts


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
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {S : Finset (HeightOneSpectrum (𝓞 F))}
namespace GlobalTheory.AdelicU
theorem _root_.solution : levelOff σ J L S = finAwayPts σ J S ⊓ levelOpen σ J L := by
  ext g
  rw [mem_levelOff, Subgroup.mem_inf, mem_finAwayPts, mem_levelOpen, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun h => ⟨fun h' v => ?_, fun h' v _ => h' v⟩
  by_cases hv : v ∈ S
  · rw [h v hv]; exact one_mem _
  · exact h' v hv
end GlobalTheory.AdelicU
