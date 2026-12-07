-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisLeviQUnit.jQ_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:17.694533+00:00
-- url     : https://prove2.me/submissions/76a56615-02b4-461e-9fe2-7026b4e65b33

import Mathlib
import Definitions.hex_e3.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_ConvGrOf
import Definitions.hex_94.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviQuotientOfBlockDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLeviQUnit
open PositivityTheory.RgEis
variable {E R : Type} [Field E] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {s : Set ι}
variable [Fintype ↥sᶜ] [DecidableEq ↥sᶜ]
variable (A : Ad E R) (ε : ℤˣ)
theorem solution (m : A.U ε ↥sᶜ) : ((jQ A ε m : A.U ε ι).1 : GL (ι ⊕ ι) R) = jG R m.1 := by 
  rfl
