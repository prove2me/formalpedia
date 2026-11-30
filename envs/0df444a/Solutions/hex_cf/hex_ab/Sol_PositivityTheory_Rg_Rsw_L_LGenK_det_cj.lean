-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.det_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:29.297536+00:00
-- url     : https://prove2.me/submissions/82646f08-bf6a-45bf-a5fb-832c98cab1af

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
theorem _root_.solution (M : Matrix n n R) : (cj s M).det = s M.det := by
  rw [cj, det_transpose, RingHom.map_det]; rfl
end PositivityTheory.Rg.Rsw.L.LGenK
