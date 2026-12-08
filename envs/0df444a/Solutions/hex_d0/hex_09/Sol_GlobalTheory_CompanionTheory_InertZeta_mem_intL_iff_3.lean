-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.InertZeta.mem_intL_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:13.61831+00:00
-- url     : https://prove2.me/submissions/e1c078ba-c1fa-40de-88a7-a7658a067ca7

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_AdditiveVectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
theorem solution {x : L} : x ∈ Formalism.UG.intL L ↔ Valued.v x ≤ 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Formalism.UG.intL; try unfold Valued.v; first | tauto | simp_all | grind | aesop)
