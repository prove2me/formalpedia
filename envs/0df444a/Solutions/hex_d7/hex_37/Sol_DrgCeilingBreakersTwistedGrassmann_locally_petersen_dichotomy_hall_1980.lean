-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.locally_petersen_dichotomy_hall_1980
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:27:26.766898+00:00
-- url     : https://prove2.me/submissions/57045070-c573-4e71-9c2b-796333e4c65c

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- 1. Conway-Smith (63v, D=4, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 193/252, deficit -1/63)
    bsmDiffNum 63 10 3 2 1 = -8 ∧
    bsmDiffNum 63 10 3 2 (-2) = 3016 ∧
    ((4 : Int) * 1 * (1 - 3) + 2 * 10 * (2 - 2) + 2 * (3 + 4)) = 6 ∧
    -- 2. Hall / Doro (65v, D=3, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 199/260, deficit -1/65)
    bsmDiffNum 65 10 3 2 1 = -8 ∧
    bsmDiffNum 65 10 3 2 (-2) = 3112 ∧
    -- 3. Complement of T(7) = KG(7,2) (21v, D=2, k=10, a1=3, c2=6): saturates at 67/84 via M > 0
    parabolaMarginNum 21 10 3 6 = 1971 ∧
    bsmDiffNum 21 10 3 6 1 = 1992 ∧
    bsmDiffNum 21 10 3 6 (-2) = 3000 := by
  decide
