-- Prove2me | Theorems.hex_33.hex_a9.Thm_BookProof_ConformalFiberDeficiency_hasDerivAt_cfSol_prime
-- name    : BookProof.ConformalFiberDeficiency.hasDerivAt_cfSol_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:16:46.995078+00:00
-- url     : https://prove2.me/theorems/33a9449b-44c1-4856-bcec-1ca01c6dba63
-- title:
--   BookProof.ConformalFiberDeficiency.hasDerivAt_cfSol'
-- statement:
--   BookProof.ConformalFiberDeficiency.hasDerivAt_cfSol'

-- Generated from ChapterConformalFiberDeficiency.lean — theorem BookProof.ConformalFiberDeficiency.hasDerivAt_cfSol'
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Mathlib
import Definitions.hex_9f.hex_f5.Def_ChapterConformalFiberDeficiency
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa



open MeasureTheory Real Filter Topology
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction

noncomputable section

theorem BookProof.ConformalFiberDeficiency.hasDerivAt_cfSol_prime (y : ℝ) :
    HasDerivAt (fun t => cfLog' t * cfSol t)
      ((((cfV y : ℝ) : ℂ) - Complex.I) * cfSol y) y := by sorry
