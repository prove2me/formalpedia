-- Prove2me | Theorems.hex_3d.hex_84.Thm_Sublemma_MO_mo_442447
-- name    : Sublemma.MO.mo_442447
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:46.656005+00:00
-- url     : https://prove2.me/theorems/3d842c8e-ae6d-5632-b7c8-e0881508c67a
-- title:
--   A strict variant of the Dedekind-MacNeille completion of the 4-element Boolean algebra
-- statement:
--   # A strict variant of the Dedekind-MacNeille completion of the 4-element Boolean algebra
--
--   Source: https://mathoverflow.net/questions/442447
--   Credit: @zarnab222-dev
--
--   For a poset P let X^Up be the set of all strict upper bounds of X and Y^Down the set of all strict lower
--   bounds of Y, and let P-bar be the system of lower subsets I of P with I = (I^Up)^Down. The source asserts:
--   for the 4-element Boolean algebra 2^2, P-bar is a 3-element chain (its figure lists {0}, {0,a,b}, 2^2).
--   This states that assertion, with 2^2 modelled as the subsets of a 2-element set ordered by inclusion.
--   Convention: order ideals are taken nonempty, as in the source's figure (the empty set also satisfies
--   I = (I^Up)^Down, since the empty set has every element as a strict upper bound, and the figure omits it).
--   A 3-element chain means: exactly three such ideals, any two comparable under inclusion.
-- source:
--   https://mathoverflow.net/questions/442447

import Mathlib
import Definitions.hex_9d.hex_35.Def_Sublemma_Rem_mo_442447

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_442447 : Pbar.card = 3 ∧ ∀ I ∈ Pbar, ∀ J ∈ Pbar, I ⊆ J ∨ J ⊆ I := by sorry
end Sublemma.MO
