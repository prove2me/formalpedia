-- Prove2me | solution 3 for PositivityTheory.CW.ExponentialKSet.single_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:11.456466+00:00
-- url     : https://prove2.me/submissions/86c8e103-3845-4c30-86a4-eb6960b8c395

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_94.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_BilinearFormCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.ExponentialKSet
variable {n : ℕ}
theorem solution (a b : Fin n) (c : ℂ) : (Matrix.single a b c)ᴴ = Matrix.single b a (star c) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.single; try unfold star; first | rfl | omega | ring | norm_num | simp_all | grind)
