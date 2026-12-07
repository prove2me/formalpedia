-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.invTransposeGL_invTransposeGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:20.58265+00:00
-- url     : https://prove2.me/submissions/097f6957-75ec-4e1e-a4d7-cfb65ab97625

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Tf PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
theorem solution (g : GL n E) :
    invTransposeGL (invTransposeGL g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
