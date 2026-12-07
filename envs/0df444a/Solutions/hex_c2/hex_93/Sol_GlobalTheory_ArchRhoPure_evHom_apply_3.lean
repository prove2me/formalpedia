-- Prove2me | solution 3 for GlobalTheory.ArchRhoPure.evHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:02:02.172184+00:00
-- url     : https://prove2.me/submissions/0ad443a0-ae50-437f-a3c6-b0dd2a8bba99

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpArchimedeanVectorActsBySchrodingerTr
import Theorems.hex_db.hex_36.Thm_GlobalTheory_ArchHeisPure_evHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix RealInnerProductSpace
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchRhoPure
theorem _root_.solution {F : Type} [Field F] [NumberField F] (a : AF F) : evHom F a = evI F a := by
  first
  | exact (GlobalTheory.ArchHeisPure.evHom_apply a)
  | (intros; exact (GlobalTheory.ArchHeisPure.evHom_apply a))
  | (apply GlobalTheory.ArchHeisPure.evHom_apply <;> first | assumption | infer_instance)
