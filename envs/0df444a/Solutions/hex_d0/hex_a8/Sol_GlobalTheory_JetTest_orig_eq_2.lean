-- Prove2me | solution 2 for GlobalTheory.JetTest.orig_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:54:53.134577+00:00
-- url     : https://prove2.me/submissions/d3929d7a-caa6-4a42-9058-81582b469a54

import Mathlib
import Definitions.hex_eb.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_SubConstMemOrig
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JetTest
open MvPolynomial Formalism.L2.Pj
variable {R : Type} [CommRing R] {ι : Type} {m : ℕ}
theorem solution : orig R ι = MvPolynomial.idealOfVars ι R := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
