-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.cj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:10.531033+00:00
-- url     : https://prove2.me/submissions/843f5ac4-7ef8-4dcb-ba7b-8274f5b1ec8e

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution {m p q : Type} [Fintype p] (M : Matrix m p R) (N : Matrix p q R) : cj s (M * N) = cj s N * cj s M := by
  ext i j; simp [cj, Matrix.mul_apply, mul_comm]
end PositivityTheory.Rg.Rsw.L.LGenK
