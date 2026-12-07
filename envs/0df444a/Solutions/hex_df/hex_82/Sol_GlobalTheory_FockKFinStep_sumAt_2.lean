-- Prove2me | solution 2 for GlobalTheory.FockKFinStep.sumAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:20.369575+00:00
-- url     : https://prove2.me/submissions/5ee15bfb-83a5-495f-a73c-938242a0f9d2

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FockKFinStep
open GlobalTheory.ThK.EvAt0.PolD LineDeriv
theorem solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ι : Type} (s : Finset ι) (g : ι → SInf F κ) (x) :
    (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
