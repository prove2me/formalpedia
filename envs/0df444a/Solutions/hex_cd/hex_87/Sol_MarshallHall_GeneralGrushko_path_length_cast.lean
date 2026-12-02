-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.path_length_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:11.452496+00:00
-- url     : https://prove2.me/submissions/c9816dd8-c595-4ba9-a8aa-5813c3325b63

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : Path a b) : (p.cast ha hb).length = p.length := by
  subst_vars
  rfl
end MarshallHall.GeneralGrushko
