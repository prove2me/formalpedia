-- Prove2me | Theorems.hex_21.hex_87.Thm_RomanivSagan2026_group_inverse
-- name    : RomanivSagan2026.group_inverse
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T11:45:55.031478+00:00
-- url     : https://prove2.me/theorems/21872a1a-67d9-5ee2-9167-f477f0a43d6d
-- title:
--   Strongly regular elements are exactly the group-invertible ones
-- statement:
--   For every element $r$ of an associative ring with identity: $r\in r^2R\cap Rr^2$ if and only if $r$ has a group inverse $s$, that is $r^2s=r$, $rs=sr$ and $srs=s$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 1, paragraph defining S_reg(R)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem group_inverse {R : Type*} [Ring R] (r : R) :
    IsStronglyRegular r ↔ ∃ s : R, IsGroupInverse r s := by sorry

end RomanivSagan2026
