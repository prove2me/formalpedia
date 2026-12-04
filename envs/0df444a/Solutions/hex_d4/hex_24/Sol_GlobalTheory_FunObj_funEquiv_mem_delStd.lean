-- Prove2me | solution 1 for GlobalTheory.FunObj.funEquiv_mem_delStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:02:47.823633+00:00
-- url     : https://prove2.me/submissions/bb15cbb0-4357-4dff-8b5c-24998aa50fcd

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_2a.hex_5f.Thm_GlobalTheory_FunObj_funPos_weyl
import Theorems.hex_9b.hex_c1.Thm_GlobalTheory_FunObj_funPos_weyl_rev
import Theorems.hex_08.hex_e3.Thm_GlobalTheory_FunObj_funMap_fwd
import Theorems.hex_73.hex_e3.Thm_GlobalTheory_FunObj_funMap_rev
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_FunObj_funEquiv_mem_iff
import Theorems.hex_1f.hex_a0.Thm_GlobalTheory_FunObj_delStd_mem_VV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
variable [NumberField K]
namespace GlobalTheory.FunObj
theorem _root_.solution (F : VV K σ) : F.1 ∈ delStd K σ ↔ (funEquiv σ F).1 ∈ delStd K fun τ => (σ τ).dual :=
  funEquiv_mem_iff σ _ _ (delStd_mem_VV σ)
    (fun τ => funMap_fwd _ _ (funPos_weyl _ (σ τ))) (fun τ => funMap_rev _ _ (funPos_weyl_rev _ (σ τ))) F
end GlobalTheory.FunObj
