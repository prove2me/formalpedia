-- Prove2me | Theorems.hex_24.hex_a9.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum
-- name    : Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:07:38.908619+00:00
-- url     : https://prove2.me/theorems/24a9bc4a-f411-570e-818c-acabb8b72a72
-- title:
--   Surjectivity onto (diameter k, 1 + diameter k]
-- statement:
--   For $k \ge 2$, every real number in $(\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$ can be written as $x + y$ with $x \in \mathrm{upperDigitSet}(k)$ and $y \in \mathrm{lowerDigitSet}(k)$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (reverse inclusion)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum (k : ℕ) (hk : 2 ≤ k) : Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by sorry
