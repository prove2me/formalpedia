-- Prove2me | Theorems.hex_19.hex_2c.Thm_Sublemma_MO_mo_90824
-- name    : Sublemma.MO.mo_90824
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:26.678738+00:00
-- url     : https://prove2.me/theorems/192c469e-e7cf-587e-8425-fb80fa526dc0
-- title:
--   Largest vertex triangle in a convex quadrilateral
-- statement:
--   Prove that the infimum over strictly convex counterclockwise quadrilaterals of the ratio of the largest vertex triangle’s area to the quadrilateral’s area is $1/2$.
-- source:
--   https://mathoverflow.net/questions/90824

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c6.hex_93.Def_Sublemma_Defs_mo_90824

set_option autoImplicit false

open Sublemma.Defs.mo_90824
open Problem

namespace Sublemma.MO
theorem mo_90824 : Phi4 = 1 / 2 := by sorry
end Sublemma.MO
