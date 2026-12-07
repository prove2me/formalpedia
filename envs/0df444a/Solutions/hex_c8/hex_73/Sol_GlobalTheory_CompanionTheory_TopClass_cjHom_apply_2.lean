-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TopClass.cjHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:03:17.0295+00:00
-- url     : https://prove2.me/submissions/011d84f3-f05b-4eb1-a21e-34acb42e5430

import Mathlib
import Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopClass
open PositivityTheory.RgTw
variable {n : ℕ}
theorem solution (U : Mat n) (hU : IsUnit U.det) (X : Mat n) : cjHom U hU X = U⁻¹ * X * U := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
