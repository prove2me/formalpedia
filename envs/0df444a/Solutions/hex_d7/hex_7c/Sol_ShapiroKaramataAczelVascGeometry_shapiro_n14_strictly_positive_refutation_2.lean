-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:16:16.793736+00:00
-- url     : https://prove2.me/submissions/afe0e5d1-1181-4119-8d8b-43891e42756b

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution :
    shapiroWitness14.length = 14 ∧
    shapiroWitness14.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness14).2 ∧
    (shapiroSumExact shapiroWitness14).1 < 7 * (shapiroSumExact shapiroWitness14).2 := by
  decide
