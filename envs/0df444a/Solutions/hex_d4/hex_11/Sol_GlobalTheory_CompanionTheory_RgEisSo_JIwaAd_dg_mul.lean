-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.dg_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:52:49.508665+00:00
-- url     : https://prove2.me/submissions/b839ed71-ba9a-42c4-81f7-f3d7d572d7da

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (x y : Rˣ) : dg ι (x * y) = dg ι x * dg ι y := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  cases a <;> simp
