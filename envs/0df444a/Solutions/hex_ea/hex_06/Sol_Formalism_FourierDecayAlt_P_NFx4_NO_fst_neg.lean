-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.fst_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T17:37:42.720818+00:00
-- url     : https://prove2.me/submissions/4274f89b-fd54-47e5-9d15-e4c14eceabce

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

set_option maxHeartbeats 400000 in
theorem solution (a : Q.Pr V) : (-a).1 = -a.1 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [Q.Pr]; done)
  | (simp [Q.Pr] <;> ring)
  | (unfold Q.Pr <;> simp)
  | (simp only [Q.Pr] <;> rfl)
