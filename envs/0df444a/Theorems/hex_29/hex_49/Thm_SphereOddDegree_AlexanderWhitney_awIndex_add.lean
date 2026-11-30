-- Prove2me | Theorems.hex_29.hex_49.Thm_SphereOddDegree_AlexanderWhitney_awIndex_add
-- name    : SphereOddDegree.AlexanderWhitney.awIndex_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:21.052643+00:00
-- url     : https://prove2.me/theorems/2949f739-1555-461f-b4b2-c1ca01f46753
-- title:
--   Alexander Whitney: aw Index add
-- statement:
--   Each summand bidegree `(p, q)` of the degree-`n` AW diagonal satisfies
--   `p + q = n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L223-L224
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L223-L224

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.awIndex_add {n : ℕ} {pq : ℕ × ℕ} (h : pq ∈ awIndex n) : pq.1 + pq.2 = n := by sorry
