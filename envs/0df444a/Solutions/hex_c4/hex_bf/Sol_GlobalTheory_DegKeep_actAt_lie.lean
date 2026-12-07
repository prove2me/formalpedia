-- Prove2me | solution 1 for GlobalTheory.DegKeep.actAt_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:57.19509+00:00
-- url     : https://prove2.me/submissions/f73ed207-fc0c-47a7-b8c0-9a6e3970665f

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Theorems.hex_e6.hex_b0.Thm_GlobalTheory_DegKeep_atPl_mul
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_DegKeep_actAt_apply
import Theorems.hex_00.hex_30.Thm_GlobalTheory_CCRFock_atPl_add
import Theorems.hex_44.hex_1c.Thm_GlobalTheory_CCRFock_atPl_smul
import Theorems.hex_57.hex_73.Thm_GlobalTheory_RealLift_Main_atPl_add
import Theorems.hex_88.hex_36.Thm_GlobalTheory_RealLift_Main_atPl_smul
import Theorems.hex_13.hex_f8.Thm_GlobalTheory_RealLift_QuadFock_atPl_mul
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_TensIrr_atPl_add
import Theorems.hex_d3.hex_9f.Thm_GlobalTheory_TensIrr_atPl_mul
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_TensIrr_atPl_smul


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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.RealLift GlobalTheory.KFixIrr GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.DegKeep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.DegKeep
theorem _root_.solution {p q : ℕ} {a : Mat p q →ₗ[ℂ] Module.End ℂ V} (h : IsKLieAct a) (w : ι) : IsKLieAct (actAt a w) := by
  intro Y Z hY hZ
  rw [actAt_apply, h Y Z hY hZ, actAt_apply, actAt_apply, ← atPl_mul, ← atPl_mul, sub_eq_add_neg, sub_eq_add_neg,
    GlobalTheory.RealLift.Main.atPl_add, ← neg_one_smul ℂ (a Z * a Y), GlobalTheory.RealLift.Main.atPl_smul, neg_one_smul]
end GlobalTheory.DegKeep
