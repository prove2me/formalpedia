-- Prove2me | Theorems.hex_1b.hex_f8.Thm_CirclePackingConstants_quarter_mesh_eleven_cell_obstructions
-- name    : CirclePackingConstants.quarter_mesh_eleven_cell_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:52:25.968426+00:00
-- url     : https://prove2.me/theorems/1bf81e77-32c6-5481-8917-05d83941ee1e
-- title:
--   Forbidden eleven-cell patterns in the quarter-square packing mesh
-- statement:
--   Partition $[0,3840]^2$ into a $4\times4$ array of closed cells of side $960$. Assign an integer point to each marked cell. For the coordinate differences of each pair of marked points assume
--
--   $$1536^2 < (|\Delta x|+1)^2+(|\Delta y|+1)^2.$$
--
--   The occupied cells cannot contain any of the 56 listed placements of 8 forbidden 11-cell patterns, including their translated, rotated and reflected placements. The mask uses row-major order starting at the bottom left, with the least significant bit first. These exclusions constrain how many mutually separated points can lie in one quarter of the square in the 36-circle problem.
-- source:
--   Direct integer geometric certificates for the eleven-point packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_eleven_cell_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 23515) ≠ 23515) ∧ (((b &&& 31327) ≠ 31327) ∧ ((b &&& 31933) ≠ 31933))) ∧ ((((b &&& 32171) ≠ 32171) ∧ ((b &&& 32173) ≠ 32173)) ∧ (((b &&& 44477) ≠ 44477) ∧ ((b &&& 46526) ≠ 46526)))) ∧ ((((b &&& 46557) ≠ 46557) ∧ (((b &&& 46811) ≠ 46811) ∧ ((b &&& 46991) ≠ 46991))) ∧ ((((b &&& 47549) ≠ 47549) ∧ ((b &&& 47711) ≠ 47711)) ∧ (((b &&& 47831) ≠ 47831) ∧ ((b &&& 47951) ≠ 47951))))) ∧ (((((b &&& 48045) ≠ 48045) ∧ (((b &&& 48075) ≠ 48075) ∧ ((b &&& 48315) ≠ 48315))) ∧ ((((b &&& 48317) ≠ 48317) ∧ ((b &&& 48445) ≠ 48445)) ∧ (((b &&& 48446) ≠ 48446) ∧ ((b &&& 48491) ≠ 48491)))) ∧ ((((b &&& 48541) ≠ 48541) ∧ (((b &&& 48565) ≠ 48565) ∧ ((b &&& 54235) ≠ 54235))) ∧ ((((b &&& 54237) ≠ 54237) ∧ ((b &&& 54703) ≠ 54703)) ∧ (((b &&& 54718) ≠ 54718) ∧ ((b &&& 54973) ≠ 54973)))))) ∧ ((((((b &&& 55771) ≠ 55771) ∧ (((b &&& 55995) ≠ 55995) ∧ ((b &&& 56023) ≠ 56023))) ∧ ((((b &&& 56173) ≠ 56173) ∧ ((b &&& 56219) ≠ 56219)) ∧ (((b &&& 56263) ≠ 56263) ∧ ((b &&& 56267) ≠ 56267)))) ∧ ((((b &&& 56282) ≠ 56282) ∧ (((b &&& 56623) ≠ 56623) ∧ ((b &&& 56637) ≠ 56637))) ∧ ((((b &&& 56667) ≠ 56667) ∧ ((b &&& 56863) ≠ 56863)) ∧ (((b &&& 58331) ≠ 58331) ∧ ((b &&& 58799) ≠ 58799))))) ∧ (((((b &&& 60251) ≠ 60251) ∧ (((b &&& 60253) ≠ 60253) ∧ ((b &&& 61871) ≠ 61871))) ∧ ((((b &&& 61933) ≠ 61933) ∧ ((b &&& 62173) ≠ 62173)) ∧ (((b &&& 62651) ≠ 62651) ∧ ((b &&& 62863) ≠ 62863)))) ∧ ((((b &&& 62887) ≠ 62887) ∧ (((b &&& 62891) ≠ 62891) ∧ ((b &&& 63583) ≠ 63583))) ∧ ((((b &&& 63611) ≠ 63611) ∧ ((b &&& 64031) ≠ 64031)) ∧ (((b &&& 64093) ≠ 64093) ∧ ((b &&& 64094) ≠ 64094))))))) := by sorry
end CirclePackingConstants
