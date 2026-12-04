-- Prove2me | Theorems.hex_08.hex_e3.Thm_GlobalTheory_FunObj_funMap_fwd
-- name    : GlobalTheory.FunObj.funMap_fwd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:57:51.039509+00:00
-- url     : https://prove2.me/theorems/08e3f50d-12fa-5f2d-97e3-921e51cc09d7
-- title:
--   Fun Obj: fun Map fwd
-- statement:
--   The Fun Obj construction uses the fun Map fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean#L150-L155

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {n e : ℕ}

theorem GlobalTheory.FunObj.funMap_fwd (A B : Submodule O (MP O n)) (h : ∀ f ∈ A, ∃ g ∈ B, (genM O n).det ^ e * g = cofAct O n f) :
    ∀ f ∈ A.map (mapAlgHom (Algebra.ofId O K)).toLinearMap, ∃ g ∈ B.map (mapAlgHom (Algebra.ofId O K)).toLinearMap,
      (genM K n).det ^ e * g = cofAct K n f := by sorry
