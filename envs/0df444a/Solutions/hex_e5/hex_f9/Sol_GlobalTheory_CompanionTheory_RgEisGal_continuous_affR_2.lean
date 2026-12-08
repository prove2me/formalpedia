-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisGal.continuous_affR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:39.864476+00:00
-- url     : https://prove2.me/submissions/3173a12d-a4b5-4bd4-8fff-ab9cded0ee40

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_6b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAffLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisGal
theorem solution (α β γ : ℝ) : Continuous (affR α β γ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold affR; first | fun_prop | continuity | measurability | simp_all | aesop)
