-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TensContr.contr_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:19.042486+00:00
-- url     : https://prove2.me/submissions/358e2edb-b479-49bb-afbb-3e952136c9ed

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ec.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensContr
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (a : V) (b : W) (l : Module.Dual ℂ W) :
    contr (a ⊗ₜ[ℂ] b) l = l b • a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
