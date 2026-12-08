-- Prove2me | solution 3 for UpperTheory.Gal.TranscendenceTraces.phiE_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:51.05037+00:00
-- url     : https://prove2.me/submissions/ac300325-2bff-490a-b684-ad4a0c37b28d

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
theorem solution (G : Shv R) (A : Sq p) (a : Sec G A.V) :
    (phiE p G).app A a = phiSec p G A.U (inc p G A.u (Sec.res A.cmp a)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold phiE; try unfold app; try unfold phiSec; first | rfl | ring | abel | norm_num | simp_all | grind)
