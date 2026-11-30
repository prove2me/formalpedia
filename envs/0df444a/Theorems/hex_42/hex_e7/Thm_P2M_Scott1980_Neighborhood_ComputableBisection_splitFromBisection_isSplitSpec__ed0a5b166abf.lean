-- Prove2me | Theorems.hex_42.hex_e7.Thm_P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
-- name    : P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:55:54.955259+00:00
-- url     : https://prove2.me/theorems/42e7583d-5cbf-55c7-9880-4cf69e59affb
-- title:
--   P2 M Scott1980 Neighborhood Computable Bisection split From Bisection is Split Spec  ed0a5b166abf: P2 M Scott1980 Neighborhood Computable Bisection split From Bisection is Split Spec  ed0a5b166abf
-- statement:
--   **`splitFromBisection` satisfies `SplitSpec'`**, completing the concrete-construction half of
--   `8.12(g)(3)`. Needs one extra hypothesis beyond `isComputableSplit_ofBisection`'s own,
--   `hQne : ∀ j, Q.X j ≠ ∅` — true for both `U`/`V` (every `ComputablePresentation` index is `mem`-
--   genuine, and both systems' `mem` structurally excludes `∅`; see `Exercise812.lean` line 199/
--   `Definition87.lean` line 96) but not derivable from `ComputableBisection`'s abstract fields alone
--   (nothing there stops `Q.X (B.left m)`, say, from being `∅` in general — only used in the "neither
--   decider fires" branch, to show the bisection's two halves are each individually `≠ ∅`, matching that
--   branch's `A ∩ Xn ≠ ∅ ↔ .1 ≠ ∅`/`A \ Xn ≠ ∅ ↔ .2 ≠ ∅` obligations). The two decider-fires branches
--   need no such hypothesis at all — `.1`/`.2` there are literally `∅`/`B'`, and the requisite `↔`s
--   reduce to `hAB` via the algebraic facts `A ∩ Xn = ∅ → A \ Xn = A` (resp. `A \ Xn = ∅ → A ∩ Xn = A`).
--   The "not presented" branch reduces to exactly `splitChoice'_isSplitSpec` (`Exercise812c.lean`),
--   verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L343-L383
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L343-L383

import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
open Scott1980.Neighborhood.ComputableBisection
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  (P : ComputablePresentation V) (hDiff : IsComputableDiff P)
  {Q : ComputablePresentation W} (B : ComputableBisection Q) (hWnomin : W.NoMinimal)

theorem P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf (hpos : V.IsPositive) (hnomin : V.NoMinimal)
    (hdiffClosed : V.DiffClosed) (hQne : ∀ j, Q.X j ≠ ∅) :
    SplitSpec' W (splitFromBisection P hDiff B hWnomin) := by sorry

alias «Scott1980».«Neighborhood».«ComputableBisection».«splitFromBisection_isSplitSpec'» := P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
