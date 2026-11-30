-- Prove2me | Theorems.hex_12.hex_cd.Thm_SphereOddDegree_AlexanderWhitney_cochainCup_degree
-- name    : SphereOddDegree.AlexanderWhitney.cochainCup_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:21.858247+00:00
-- url     : https://prove2.me/theorems/12cd1c74-8142-5e9d-b7fe-17ed8cc53b32
-- title:
--   Alexander Whitney: cochain Cup degree
-- statement:
--   **Output / coboundary degree bookkeeping for the cup product.** The cup
--   product `cochainCup p q φ ψ` has output degree `p + q`, and the coboundary
--   `δ(φ ⌣ ψ)` lives in degree `(p+q)+1`, which equals both `(p+1)+q` (the degree of
--   `δφ ⌣ ψ`) and `p+(q+1)` (the degree of `φ ⌣ δψ`). This is the degree
--   compatibility that the Leibniz identity needs.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L99-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L99-L101

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.cochainCup_degree (p q : ℕ) :
    (p + q) + 1 = (p + 1) + q ∧ (p + q) + 1 = p + (q + 1) := by sorry
