-- Prove2me | solution 1 for GlobalTheory.CMVal.LatEnt.differentiable_zterm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:30.912205+00:00
-- url     : https://prove2.me/submissions/25d699b3-dd8c-4faf-abc9-9118d16f4861

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TsumIdealMulAbsNormCpowEqExpTsum
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Theorems.hex_8f.hex_9b.Thm_GlobalTheory_CMVal_ObjModel_modF_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.LatEnt
theorem _root_.solution (χ : HChar E) (z : (Af E)ˣ) : Differentiable ℂ fun s => zterm χ s z :=
  Differentiable.const_mul (Differentiable.const_cpow differentiable_id
    (Or.inl (by exact_mod_cast (ObjModel.modF_pos z).ne'))) _
end GlobalTheory.CMVal.LatEnt
