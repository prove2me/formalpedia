-- Prove2me | Theorems.hex_2e.hex_ef.Thm_GlobalTheory_HoweR_TensAlg_atPl_tprod_eq_zero
-- name    : GlobalTheory.HoweR.TensAlg.atPl_tprod_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:37.363848+00:00
-- url     : https://prove2.me/theorems/2eef4982-e318-5a7a-8a60-258a896c1e68
-- title:
--   Tens Alg: at Pl tprod eq zero
-- statement:
--   The Tens Alg construction uses the at Pl tprod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactors.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactors.lean#L46-L49

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclicStatement
import Definitions.hex_88.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommuteStatement
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactorStatement
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPiTensorSpanAllFactorsOfJointKernelStatement
import Definitions.hex_64.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSpanAllFactorsSupFiniteSingletonStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodCyclicModuloSpanSomeFactorStatement
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactors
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

theorem GlobalTheory.HoweR.TensAlg.atPl_tprod_eq_zero (w : T) (L : Module.End ℂ (V w)) (v : ∀ i, V i) (h : L (v w) = 0) :
    atPl w L (PiTensorProduct.tprod ℂ v) = 0 := by sorry
