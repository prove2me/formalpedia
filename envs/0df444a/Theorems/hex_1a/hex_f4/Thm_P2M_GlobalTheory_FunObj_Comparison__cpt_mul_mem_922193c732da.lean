-- Prove2me | Theorems.hex_1a.hex_f4.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_mul_mem_922193c732da
-- name    : P2M_GlobalTheory_FunObj_Comparison__cpt_mul_mem_922193c732da
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:31:51.499777+00:00
-- url     : https://prove2.me/theorems/1af4c195-a235-5b41-98ae-b4a7d21f1593
-- title:
--   P2 M Global Theory Fun Obj Comparison  cpt mul mem 922193c732da: P2 M Global Theory Fun Obj Comparison  cpt mul mem 922193c732da
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  cpt mul mem 922193c732da construction uses the P2 M Global Theory Fun Obj Comparison  cpt mul mem 922193c732da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L122-L125

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem P2M_GlobalTheory_FunObj_Comparison__cpt_mul_mem_922193c732da {w : Pl D.host.E} {z e a : EAf D} (h : z = e * a) (he : cpt (D := D) w e = 0) :
    cpt (D := D) w z ∈ w.adicCompletionIntegers D.host.E := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«cpt_mul_mem» := P2M_GlobalTheory_FunObj_Comparison__cpt_mul_mem_922193c732da
