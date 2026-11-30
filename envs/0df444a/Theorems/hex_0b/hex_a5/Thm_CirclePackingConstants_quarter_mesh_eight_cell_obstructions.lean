-- Prove2me | Theorems.hex_0b.hex_a5.Thm_CirclePackingConstants_quarter_mesh_eight_cell_obstructions
-- name    : CirclePackingConstants.quarter_mesh_eight_cell_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:26:08.554146+00:00
-- url     : https://prove2.me/theorems/0ba529b2-421e-53f0-ab11-572477cdbe29
-- title:
--   Forbidden eight-cell patterns in the quarter-square packing mesh
-- statement:
--   Partition $[0,3840]^2$ into a $4\times4$ array of closed cells of side $960$. Assign an integer point to each marked cell. For the coordinate differences of each pair of marked points assume
--
--   $$1536^2 < (|\Delta x|+1)^2+(|\Delta y|+1)^2.$$
--
--   The occupied cells cannot contain any of the 52 listed placements of 6 forbidden 8-cell patterns, including their translated, rotated and reflected placements. The mask uses row-major order starting at the bottom left, with the least significant bit first. These exclusions constrain how many mutually separated points can lie in one quarter of the square in the 36-circle problem.
-- source:
--   Direct integer geometric certificates for the eleven-point packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_eight_cell_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 1005) ≠ 1005) ∧ (((b &&& 1695) ≠ 1695) ∧ ((b &&& 2940) ≠ 2940))) ∧ (((b &&& 3195) ≠ 3195) ∧ (((b &&& 3555) ≠ 3555) ∧ ((b &&& 3990) ≠ 3990)))) ∧ ((((b &&& 4958) ≠ 4958) ∧ (((b &&& 6551) ≠ 6551) ∧ ((b &&& 8926) ≠ 8926))) ∧ ((((b &&& 9916) ≠ 9916) ∧ ((b &&& 11571) ≠ 11571)) ∧ (((b &&& 11859) ≠ 11859) ∧ ((b &&& 13157) ≠ 13157))))) ∧ (((((b &&& 13266) ≠ 13266) ∧ (((b &&& 13651) ≠ 13651) ∧ ((b &&& 13794) ≠ 13794))) ∧ (((b &&& 15716) ≠ 15716) ∧ (((b &&& 16080) ≠ 16080) ∧ ((b &&& 17591) ≠ 17591)))) ∧ ((((b &&& 18131) ≠ 18131) ∧ (((b &&& 18348) ≠ 18348) ∧ ((b &&& 19404) ≠ 19404))) ∧ ((((b &&& 21350) ≠ 21350) ∧ ((b &&& 22067) ≠ 22067)) ∧ (((b &&& 24863) ≠ 24863) ∧ ((b &&& 25942) ≠ 25942)))))) ∧ ((((((b &&& 26165) ≠ 26165) ∧ (((b &&& 26314) ≠ 26314) ∧ ((b &&& 26767) ≠ 26767))) ∧ (((b &&& 27120) ≠ 27120) ∧ (((b &&& 27302) ≠ 27302) ∧ ((b &&& 31121) ≠ 31121)))) ∧ ((((b &&& 31432) ≠ 31432) ∧ (((b &&& 31556) ≠ 31556) ∧ ((b &&& 35230) ≠ 35230))) ∧ ((((b &&& 36007) ≠ 36007) ∧ ((b &&& 42700) ≠ 42700)) ∧ (((b &&& 44134) ≠ 44134) ∧ ((b &&& 47040) ≠ 47040))))) ∧ (((((b &&& 51120) ≠ 51120) ∧ (((b &&& 51828) ≠ 51828) ∧ ((b &&& 51884) ≠ 51884))) ∧ (((b &&& 52066) ≠ 52066) ∧ (((b &&& 52330) ≠ 52330) ∧ ((b &&& 52404) ≠ 52404)))) ∧ ((((b &&& 56880) ≠ 56880) ∧ (((b &&& 58673) ≠ 58673) ∧ ((b &&& 59800) ≠ 59800))) ∧ ((((b &&& 60706) ≠ 60706) ∧ ((b &&& 61718) ≠ 61718)) ∧ (((b &&& 63622) ≠ 63622) ∧ ((b &&& 63840) ≠ 63840))))))) := by sorry
end CirclePackingConstants
