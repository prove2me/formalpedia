-- Prove2me | Theorems.hex_2d.hex_10.Thm_HMS_mirror_exchange_preserves_calabi_yau
-- name    : HMS.mirror_exchange_preserves_calabi_yau
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:44:45.432716+00:00
-- url     : https://prove2.me/theorems/2d102cce-c070-57e1-835b-6dac512ffee5
-- title:
--   The mirror-exchanged diamond of a Calabi–Yau diamond is again a Calabi–Yau diamond
-- statement:
--   The mirror of a Calabi-Yau diamond is again a Calabi-Yau diamond: if h satisfies the pi-rotation invariance h^(p,q) = h^(n-p,n-q) within the diamond (IsCalabiYauDiamond), then so does mirrorDiamond n h.  Proof route: unfold the definition - the goal h (n-p) q = h (n-(n-p)) (n-(n-q)) becomes h (n-p) q = h p (n-q) by nat_le_sub_sub, then the pi-symmetry at (p, n-q) gives h (n-p) (n-(n-q)) and the second collapse gives h (n-p) q.  The pi/2 rotation relating a mirror pair composes with the pi rotation: the mirror side of a pair is again a Calabi-Yau diamond.
-- source:
--   Wikipedia, Homological mirror symmetry, https://en.wikipedia.org/wiki/Homological_mirror_symmetry (source of the quoted statements, reproduced verbatim in the definition file) ('for any Calabi–Yau manifold the Hodge diamond is unchanged by a rotation by π radians and the Hodge diamonds of mirror Calabi–Yau manifolds are related by a rotation by π/2 radians.')

import Mathlib
import Definitions.hex_43.hex_2e.Def_HMS

/-!
The mirror of a Calabi–Yau diamond is again a Calabi–Yau diamond: "for any Calabi–Yau
manifold the Hodge diamond is unchanged by a rotation by π radians and the Hodge
diamonds of mirror Calabi–Yau manifolds are related by a rotation by π/2 radians" —
the two rotations compose, so the π/2-rotated (mirror-exchanged) diamond of a
Calabi–Yau manifold is itself π-rotation invariant.
-/

namespace HMS

theorem mirror_exchange_preserves_calabi_yau (n : ℕ) (h : ℕ → ℕ → ℕ)
    (hcy : HMS.IsCalabiYauDiamond n h) :
    HMS.IsCalabiYauDiamond n (HMS.mirrorDiamond n h) := by sorry

end HMS
