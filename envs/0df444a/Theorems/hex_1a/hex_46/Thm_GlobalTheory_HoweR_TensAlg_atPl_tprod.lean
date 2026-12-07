-- Prove2me | Theorems.hex_1a.hex_46.Thm_GlobalTheory_HoweR_TensAlg_atPl_tprod
-- name    : GlobalTheory.HoweR.TensAlg.atPl_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:06.692956+00:00
-- url     : https://prove2.me/theorems/1a46d3e5-aa03-5455-8fa9-8aeaa71ae86d
-- title:
--   Tens Alg: at Pl tprod
-- statement:
--   The Tens Alg construction uses the at Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactors.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactors.lean#L36-L44

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclicStatement
import Definitions.hex_88.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommuteStatement
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactorStatement
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPiTensorSpanAllFactorsOfJointKernelStatement
import Definitions.hex_64.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSpanAllFactorsSupFiniteSingletonStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodCyclicModuloSpanSomeFactorStatement
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactors
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_DegKeep_atPl_tprod
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_FockVac_atPl_tprod
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_HoweR_JointKer_atPl_tprod
import Theorems.hex_b1.hex_b8.Thm_GlobalTheory_HoweR_TensQuad_atPl_tprod
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_TensIrr_atPl_tprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensAlg
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem GlobalTheory.HoweR.TensAlg.atPl_tprod (w : T) (L : Module.End ℂ (V w)) (v : ∀ i, V i) :
    atPl w L (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (Function.update v w (L (v w))) := by sorry
