-- Prove2me | solution 1 for Formalism.L2.KerInert.KGLt.first_kernel_law_global_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:59:10.130395+00:00
-- url     : https://prove2.me/submissions/6259adec-901e-41ab-8f19-1e2aaf6a1782

import Definitions.hex_e0.hex_85.Def_Formalism_LocalToGlobal_InertKernelTheory_TranslatesOfInertKernelAtPlace
import Definitions.hex_2b.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelLawGlobal
import Definitions.hex_52.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K1RepresentativesLTOfDictionary
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
import Theorems.hex_6f.hex_fe.Thm_Formalism_L2_KerInert_KGLt_first_kernel_small_of_frame_twist
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_3e.hex_ab.Thm_Formalism_L2_KerInert_admissible_eleventh_inert
import Theorems.hex_a6.hex_8d.Thm_Formalism_L2_KerInert_admissible_second_of_variant
import Theorems.hex_b5.hex_b1.Thm_Formalism_L2_KerInert_admissible_third_of_second_eleventh
import Theorems.hex_f9.hex_06.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_adm_two_pendant_iff_representative
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.KGLt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert.KG
variable {p : ℕ} [Fact p.Prime]
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert.KGLt
theorem _root_.solution : TranslatesOfInertKernelAtPlace := by
  intro D p _ h5 X _ E hfin hst g hLT pos fd cc δ B χ lam SS cl Ξ₀ muT ρ hAt hIn hM hcc hδ hχ hlam hLam hAdm hCl hXi hSc
    hρ hMI hL
  subst hlam
  have hK := first_kernel_small_of_frame_twist D h5 X E hfin g hLT pos fd cc δ B χ SS cl Ξ₀ muT ρ hAt hIn hM hcc hδ hχ hLam hAdm hCl hXi hSc
    hρ hMI hL
  have h2b := (Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.adm_two_pendant_iff_representative D X E hfin hst hLT pos _).2 hK
  exact ⟨Formalism.L2.KerInert.admissible_second_of_variant D X E hfin hst hLT pos _ h2b, h2b,
    Formalism.L2.KerInert.admissible_third_of_second_eleventh D X E hfin hst hLT pos _ h2b
      (Formalism.L2.KerInert.admissible_eleventh_inert D cc δ p g hLT hAt h5 hIn hM X _ rfl)⟩
end Formalism.L2.KerInert.KGLt
