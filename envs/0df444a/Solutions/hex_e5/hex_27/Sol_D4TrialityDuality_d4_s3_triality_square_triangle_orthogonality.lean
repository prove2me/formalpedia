-- Prove2me | solution 1 for D4TrialityDuality.d4_s3_triality_square_triangle_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:12:23.592782+00:00
-- url     : https://prove2.me/submissions/29167378-2e9c-4f0c-af82-2dcc2736cc37

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    d4Roots.length = 24 ∧
    d4Roots.all (fun v => v4NormSq v == 2) = true ∧
    d4Triangles.length = 96 ∧
    d4Triangles.all isRainbowTri = true ∧
    d4Squares.length = 72 ∧
    (d4Squares.filter isPlanarSq).length = 24 ∧
    (d4Squares.filter isCrossBlockSq).length = 48 ∧
    d4Squares.all isIntraBlockSq = true ∧
    d4Roots.all (fun r => (d4Roots.filter (fun u => isD4Root (v4Sub u r))).length == 8) = true := by
  decide
