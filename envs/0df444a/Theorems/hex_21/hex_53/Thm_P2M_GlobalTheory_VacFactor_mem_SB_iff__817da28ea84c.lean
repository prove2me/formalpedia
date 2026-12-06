-- Prove2me | Theorems.hex_21.hex_53.Thm_P2M_GlobalTheory_VacFactor_mem_SB_iff__817da28ea84c
-- name    : P2M_GlobalTheory_VacFactor_mem_SB_iff__817da28ea84c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:00:40.837433+00:00
-- url     : https://prove2.me/theorems/2153e635-b9fb-5a79-a4eb-837a7baf7171
-- title:
--   P2 M Global Theory Vac Factor mem SB iff  817da28ea84c: P2 M Global Theory Vac Factor mem SB iff  817da28ea84c
-- statement:
--   The P2 M Global Theory Vac Factor mem SB iff  817da28ea84c construction uses the P2 M Global Theory Vac Factor mem SB iff  817da28ea84c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L15-L16

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigen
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open scoped Classical
open GlobalTheory GlobalTheory.VacFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_VacFactor_mem_SB_iff__817da28ea84c {X : Type} [TopologicalSpace X] (f : X → ℂ) :
    f ∈ SB X ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry

alias «GlobalTheory».«VacFactor».«mem_SB_iff'» := P2M_GlobalTheory_VacFactor_mem_SB_iff__817da28ea84c
