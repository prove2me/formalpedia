-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.NO.fst_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:24.399392+00:00
-- url     : https://prove2.me/submissions/6961e7e3-1e2b-4176-b4c7-8c75d3eaee66

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (c : ℂ) : (algebraMap ℂ (Q.Pr V) c).1 = algebraMap ℂ (Module.End ℂ V) c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
