-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.coefInMv_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:51.707731+00:00
-- url     : https://prove2.me/submissions/29acf26c-b5ce-4b75-a8c6-5df9807968e7

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_93.hex_f8.Thm_Formalism_L2_KerInert_AlgP_selM_mulVec
import Theorems.hex_bd.hex_25.Thm_Formalism_L2_KerInert_AlgP_coefIn_linSubst
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (f : (τ → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) (g : τ → ι) (M : IntermediateField ℚ ℂ)
    (h : CoefInMv f M) : CoefInMv (fun w : ι → ℂ => f (fun t => w (g t))) M := by
  have e : (fun w : ι → ℂ => f (fun t => w (g t))) = fun w => f ((selM g).mulVec w) := by
    funext w
    rw [selM_mulVec]
  intro ν
  rw [e, Formalism.L2.Th1.H.taylorMvComp τ ι (selM g) f (hf 0 (Set.mem_univ _))]
  refine coefIn_linSubst M _ (fun i j => ?_) _ h ν
  unfold selM
  split_ifs
  · exact one_mem _
  · exact zero_mem _
end Formalism.L2.KerInert.AlgP
