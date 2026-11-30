-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.fst_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T17:37:43.438663+00:00
-- url     : https://prove2.me/submissions/9e7f4332-fa18-46f1-b6d4-df468ab76cca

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
theorem solution (a b : Q.Pr V) : (a - b).1 = a.1 - b.1 := by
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
