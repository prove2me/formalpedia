-- Prove2me | solution 2 for GlobalTheory.VacFactor.setOn_empty
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:18:43.778931+00:00
-- url     : https://prove2.me/submissions/7ecbb61e-36cd-4684-816c-c8fa5cfd7e6a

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
theorem solution (y : κ → Af F) (z₀ : ∀ v : Pl F, κ → Fv F v) : setOn ∅ y z₀ = y := by
  funext i
  simp only [GlobalTheory.VacFactor.setOn, Finset.sum_empty, add_zero]
