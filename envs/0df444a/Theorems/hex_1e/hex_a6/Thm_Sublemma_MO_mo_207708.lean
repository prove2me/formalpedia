-- Prove2me | Theorems.hex_1e.hex_a6.Thm_Sublemma_MO_mo_207708
-- name    : Sublemma.MO.mo_207708
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:29.643578+00:00
-- url     : https://prove2.me/theorems/1ea6214e-add1-58a0-944b-1d4245494f78
-- title:
--   A symmetric-difference example in a group with torsion
-- statement:
--   # A symmetric-difference example in a group with torsion
--   The question asks whether B = xB △ yB is possible in a torsion-free group.
--   In the additive group ℤ/3ℤ, B = {0,1}, x = 1 and y = 2 give such an
--   example. This shows the equation can hold when the torsion-free condition
--   is dropped.
--
--   Source: https://mathoverflow.net/questions/207708
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/207708

import Mathlib
import Definitions.hex_3b.hex_40.Def_Sublemma_Rem_mo_207708

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_207708 : B ≠ ∅ ∧
    ((B.image (fun b => 1+b)) \ (B.image (fun b => 2+b))) ∪
    ((B.image (fun b => 2+b)) \ (B.image (fun b => 1+b))) = B := by sorry
end Sublemma.MO
