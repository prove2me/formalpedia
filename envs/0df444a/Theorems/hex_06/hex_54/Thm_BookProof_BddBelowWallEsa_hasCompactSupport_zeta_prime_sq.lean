-- Prove2me | Theorems.hex_06.hex_54.Thm_BookProof_BddBelowWallEsa_hasCompactSupport_zeta_prime_sq
-- name    : BookProof.BddBelowWallEsa.hasCompactSupport_zeta_prime_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:37:17.543413+00:00
-- url     : https://prove2.me/theorems/0654d696-a927-43c9-b336-419521c57c21
-- title:
--   BookProof.BddBelowWallEsa.hasCompactSupport_zeta'_sq
-- statement:
--   BookProof.BddBelowWallEsa.hasCompactSupport_zeta'_sq

-- Generated from ChapterBddBelowWallEsa.lean — theorem BookProof.BddBelowWallEsa.hasCompactSupport_zeta'_sq
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Definitions.hex_b8.hex_3e.Def_ChapterWeakSecondDerivative
import Mathlib
import Definitions.hex_36.hex_c3.Def_ChapterBddBelowWallEsa
open BookProof.BddBelowWallEsa



open MeasureTheory Metric Filter Topology Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction BookProof.WeakSecondDeriv

noncomputable section

theorem BookProof.BddBelowWallEsa.hasCompactSupport_zeta_prime_sq {r : ℝ} (hr : 0 < r) :
    @HasCompactSupport ℝ ℝ _ instMulZeroClassOfSemiring.toZero
      (fun x => (zeta' r x) ^ 2) := by sorry
