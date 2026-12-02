-- Prove2me | solution 1 for SYZ.mirror_obj_involutive
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:48.674363+00:00
-- url     : https://prove2.me/submissions/1a0ed356-209f-4c61-ad97-1431d55e5319

import Definitions.hex_0d.hex_4c.Def_SYZ
import Mathlib
import Mathlib.Tactic

/-!
The mirror dictionary is an involution on objects: "the duality is encoded in the
fact that Jac(Jac(T))=T so T and T̂ are indeed dual under this construction" —
applying the semi-flat dictionary twice returns the original object: sections are
dual to bundles and bundles back to sections, fibres to skyscraper sheaves and
skyscraper sheaves back to fibres.
-/

namespace SYZ

theorem _root_.solution (o : SYZ.DictionaryObj) :
    SYZ.mirrorObj (SYZ.mirrorObj o) = o  := by
  intros
  unfold mirrorObj at *
  aesop (config := { terminal := true })


end SYZ
