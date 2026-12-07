-- Prove2me | solution 1 for GlobalTheory.T.unit_ideles_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:40.427613+00:00
-- url     : https://prove2.me/submissions/0514260c-2e36-4da2-8b3e-4497e32ca3a2

import Mathlib
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpenStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_07.hex_a4.Thm_GlobalTheory_ThK_ConeEuler_isOpen_setOf_forall_unitAt_mem_unitsAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], IsOpen {l : (AE F E)ˣ | ∀ v : Pl F, unitAt E v l ∈ unitsAt E v} := by
  first | exact @GlobalTheory.ThK.ConeEuler.isOpen_setOf_forall_unitAt_mem_unitsAt | exact GlobalTheory.ThK.ConeEuler.isOpen_setOf_forall_unitAt_mem_unitsAt | (intros; apply GlobalTheory.ThK.ConeEuler.isOpen_setOf_forall_unitAt_mem_unitsAt <;> assumption)
end _root_.GlobalTheory.T
