-- Prove2me | Theorems.hex_02.hex_55.Thm_BornRigidity_overcomplete_ceiling_mono
-- name    : BornRigidity.overcomplete_ceiling_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:31:28.818013+00:00
-- url     : https://prove2.me/theorems/02551c38-dca1-5969-a281-63a2458f7157
-- title:
--   Overcomplete ceiling mono: Theorem 6: Monotonicity of the high-degree equal-trace ceiling d^2/N for N >= d + 2
-- statement:
--   Theorem 6: Monotonicity of the high-degree equal-trace ceiling d^2/N for N >= d + 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.overcomplete_ceiling_mono` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L267-L270

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.overcomplete_ceiling_mono (d N : Nat) (hN : N >= d + 2) :
    d * d * (d + 2) <= d * d * N := by sorry
