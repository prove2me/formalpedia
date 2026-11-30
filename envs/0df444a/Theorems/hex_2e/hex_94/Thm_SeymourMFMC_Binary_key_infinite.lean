-- Prove2me | Theorems.hex_2e.hex_94.Thm_SeymourMFMC_Binary_key_infinite
-- name    : SeymourMFMC.Binary.key_infinite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:16.603025+00:00
-- url     : https://prove2.me/theorems/2e942b5d-699b-5407-bb34-962bdac8ba0e
-- title:
--   Seymour's theorem, "if" direction, on an infinite ground type
-- statement:
--   Let $\beta$ be an infinite type. Every binary clutter on $\beta$ with no $Q_6$ minor is Mengerian.
--
--   The main theorem for an arbitrary element type follows by embedding into an infinite type.
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 209, Theorem

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5

namespace SeymourMFMC.Binary

/-- Seymour 1977, Theorem, p. 209, "if" direction, over a type with infinitely many elements: a
binary clutter with no `Q₆` minor is Mengerian. -/
theorem key_infinite {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) : IsMengerian L := by sorry
end SeymourMFMC.Binary
