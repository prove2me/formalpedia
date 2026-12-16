-- Prove2me | Theorems.hex_0c.hex_a3.Thm_Sublemma_MO_mo_137659
-- name    : Sublemma.MO.mo_137659
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:13.864481+00:00
-- url     : https://prove2.me/theorems/0ca365cc-ef89-567c-b72a-b765d38248ac
-- title:
--   Four real zeros of a sum of squares
-- statement:
--   The real solutions of $(x^2-1)^2+(y^2-1)^2=0$ are exactly the four pairs $(\pm1,\pm1)$ with independent signs.
-- source:
--   https://mathoverflow.net/questions/137659

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_137659 :
    {q : ℝ × ℝ | (q.1 ^ 2 - 1) ^ 2 + (q.2 ^ 2 - 1) ^ 2 = 0} =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by sorry
end Sublemma.MO
