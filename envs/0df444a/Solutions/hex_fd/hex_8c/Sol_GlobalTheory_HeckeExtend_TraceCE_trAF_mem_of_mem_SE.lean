-- Prove2me | solution 1 for GlobalTheory.HeckeExtend.TraceCE.trAF_mem_of_mem_SE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:29.59942+00:00
-- url     : https://prove2.me/submissions/cd3866ab-5cbb-4752-82a5-5aee2d9815d4

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
import Theorems.hex_f7.hex_cd.Thm_GlobalTheory_HeckeExtend_TraceCE_trAF_tmul
import Theorems.hex_83.hex_e2.Thm_GlobalTheory_HeckeExtend_TraceCE_gen_eq
import Theorems.hex_15.hex_c3.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_zero
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_add
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_neg
import Theorems.hex_60.hex_7e.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.TraceCE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeExtend.TraceCE
theorem _root_.solution {z : AF F ⊗[F] E} (hz : z ∈ SE F E) : trAF z ∈ intF F 1 := by
  induction hz using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨s, hs, o, rfl⟩ := hg
    rw [gen_eq, trAF_tmul]
    have hi : IsIntegral ℤ (Algebra.trace F E (o : E)) := Algebra.isIntegral_trace o.2
    exact intF_one_mul (intF_algebraMap (⟨_, hi⟩ : 𝓞 F)) hs
  | zero => rw [map_zero]; exact intF_zero
  | add a b _ _ ha hb => rw [map_add]; exact intF_add ha hb
  | neg a _ ha => rw [map_neg]; exact intF_neg ha
end GlobalTheory.HeckeExtend.TraceCE
