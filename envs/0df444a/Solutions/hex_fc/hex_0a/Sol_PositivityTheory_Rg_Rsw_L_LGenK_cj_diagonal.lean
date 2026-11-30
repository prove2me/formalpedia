-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.cj_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:59.102884+00:00
-- url     : https://prove2.me/submissions/3932b9f3-ae91-4675-bed2-ba566de843bc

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
omit [Fintype n]
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution (f : n → R) : cj s (diagonal f) = diagonal fun i => s (f i) := by
  ext i j; simp [cj, Matrix.diagonal_apply]; split_ifs <;> simp_all [eq_comm]
end PositivityTheory.Rg.Rsw.L.LGenK
