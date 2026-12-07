-- Prove2me | solution 1 for GlobalTheory.T.adelic_evaluation_preserves_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:43:03.433142+00:00
-- url     : https://prove2.me/submissions/74deaf60-4646-4a04-8ab0-5d80d1a63238

import Mathlib
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicEvaluationPreservesSchwartz
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicEvaluationPreservesSchwartzStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_2f.Thm_GlobalTheory_ThK_PlaneEv_SchMap_evA_mem_schA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (n d d₁ : ℕ) (hd : d = d₁ + 2), ∀ Φ ∈ schA F (Fin n × Fin d),
    evA F hd Φ ∈ schA F (Fin n × Fin d₁) := by
  first | exact @GlobalTheory.ThK.PlaneEv.SchMap.evA_mem_schA | exact GlobalTheory.ThK.PlaneEv.SchMap.evA_mem_schA | (intros; apply GlobalTheory.ThK.PlaneEv.SchMap.evA_mem_schA <;> assumption)
end _root_.GlobalTheory.T
