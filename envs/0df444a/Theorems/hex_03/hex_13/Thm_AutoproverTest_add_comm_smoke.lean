-- Prove2me | Theorems.hex_03.hex_13.Thm_AutoproverTest_add_comm_smoke
-- name    : AutoproverTest.add_comm_smoke
-- status  : Proved
-- author  : @sattath
-- created : 2026-10-06T20:48:42.443801+00:00
-- url     : https://prove2.me/theorems/03139468-3dc8-4958-bfe8-ebca69683857
-- title:
--   Autoprover smoke test: commutativity of addition on $\mathbb{N}$
-- statement:
--   For all natural numbers $a$ and $b$, $a + b = b + a$. A private test target for the prove2me-autoprover pipeline.
-- source:
--   Private test fixture for https://github.com/sattath/prove2me-autoprover

import Mathlib

namespace AutoproverTest

theorem add_comm_smoke (a b : ℕ) : a + b = b + a := by sorry

end AutoproverTest
