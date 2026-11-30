-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.Intw.qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:57.921562+00:00
-- url     : https://prove2.me/submissions/fa6b5e8c-8c52-407f-8bf2-6b31358746ec

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Theorems.hex_d0.hex_d7.Thm_PositivityTheory_RgBcC_RealD_Intw_add
import Theorems.hex_de.hex_df.Thm_PositivityTheory_RgBcC_RealD_Intw_mul
import Theorems.hex_c2.hex_93.Thm_PositivityTheory_RgBcC_RealD_Intw_zero
import Theorems.hex_88.hex_8c.Thm_PositivityTheory_RgBcC_RealD_Intw_algebraMap
import Theorems.hex_51.hex_2d.Thm_PositivityTheory_RgBcC_RealD_Intw_intCast
import Theorems.hex_4f.hex_a5.Thm_PositivityTheory_RgBcC_RealD_Intw_sum
import Theorems.hex_03.hex_2b.Thm_PositivityTheory_RgBcC_RealD_Intw_ofFn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W)
variable {π}
namespace PositivityTheory.RgBcC.RealD
namespace Intw
theorem _root_.solution {F : Fin n → Fin n → Module.End ℂ V} {G : Fin n → Fin n → Module.End ℂ W}
    (h : ∀ a b, Intw π (F a b) (G a b)) {t : ℕ} (r c : Fin t → Fin n) (u : ℂ) :
    Intw π (Formalism.REAL.qminor F r c u) (Formalism.REAL.qminor G r c u) := by
  unfold Formalism.REAL.qminor
  refine Intw.sum _ fun σ => (Intw.intCast _).mul (Intw.ofFn fun k => ?_)
  unfold Formalism.REAL.Tm
  refine Intw.add ?_ (h _ _)
  split_ifs
  · exact Intw.algebraMap _
  · exact Intw.zero
end Intw
end PositivityTheory.RgBcC.RealD
