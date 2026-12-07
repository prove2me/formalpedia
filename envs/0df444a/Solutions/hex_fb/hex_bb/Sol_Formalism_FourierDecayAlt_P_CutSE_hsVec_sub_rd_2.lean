-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.hsVec_sub_rd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:19.548164+00:00
-- url     : https://prove2.me/submissions/f5fd87b1-4e2a-42d5-a705-dbf30eaf6a80

import Definitions.hex_ce.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDAsm
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem solution (A A' : Wq →L[ℂ] Wp) : B.hsVec (A - A') = B.hsVec A - B.hsVec A' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
