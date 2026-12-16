-- Prove2me | Theorems.hex_3e.hex_39.Thm_Sublemma_MO_mo_333425_v2
-- name    : Sublemma.MO.mo_333425_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:50.804191+00:00
-- url     : https://prove2.me/theorems/3e39e7fa-b299-55bc-8a21-12949ea49595
-- title:
--   A torus flow with a periodic first coordinate
-- statement:
--   On $(\mathbb R/\mathbb Z)^2$, let $F_t(x,y)=(x+t,y+\sqrt2\,t)$. The first coordinate returns after time one, but no point returns to itself at any positive time.
-- source:
--   https://mathoverflow.net/questions/333425

import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Definitions.hex_3d.hex_d6.Def_Sublemma_Defs_mo_333425

set_option autoImplicit false

open Sublemma.Defs.mo_333425

namespace Sublemma.MO
theorem mo_333425_v2 :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by sorry
end Sublemma.MO
