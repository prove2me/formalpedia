-- Prove2me | Theorems.hex_3e.hex_3d.Thm_YM185_z_butterfly
-- name    : YM185.z_butterfly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:46:59.354512+00:00
-- url     : https://prove2.me/theorems/3e3da261-de0e-56c4-8f71-c247c1262e47
-- title:
--   Z butterfly: Constructive signed-integer butterfly identity (representing (x+y)^2 + (x-y)^2 = 2(x^2 + y^2)
-- statement:
--   Constructive signed-integer butterfly identity (representing (x+y)^2 + (x-y)^2 = 2(x^2 + y^2)
--       with cleared subtractions): zsqP(x+y) + zsqP(x-y) + 2*(zsqN x + zsqN y) =
--       2*(zsqP x + zsqP y) + (zsqN(x+y) + zsqN(x-y)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM185.z_butterfly` from `src/lean/Core.lean` (`ARR-2026-7GGS5D5S809VDV91`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-C", AIRR.SCIENCE record ARR-2026-7GGS5D5S809VDV91, https://airr.science/papers/ARR-2026-7GGS5D5S809VDV91/ — src/lean/Core.lean#L61-L134

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem YM185.z_butterfly (x y : Z) :
    (zsqP (zadd x y) + zsqP (zsub x y)) + 2 * (zsqN x + zsqN y) =
    2 * (zsqP x + zsqP y) + (zsqN (zadd x y) + zsqN (zsub x y)) := by sorry
