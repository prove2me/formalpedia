-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:11.296723+00:00
-- url     : https://prove2.me/submissions/afc08e49-2be3-4617-b9fd-e551092eec08

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution :
    shapiroWitness14.length = 14 ∧
    shapiroWitness14.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness14).2 ∧
    (shapiroSumExact shapiroWitness14).1 < 7 * (shapiroSumExact shapiroWitness14).2 := by
  decide +kernel
