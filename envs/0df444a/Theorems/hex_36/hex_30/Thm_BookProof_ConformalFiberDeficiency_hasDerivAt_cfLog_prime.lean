-- Prove2me | Theorems.hex_36.hex_30.Thm_BookProof_ConformalFiberDeficiency_hasDerivAt_cfLog_prime
-- name    : BookProof.ConformalFiberDeficiency.hasDerivAt_cfLog_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:16:36.047556+00:00
-- url     : https://prove2.me/theorems/363042ec-deeb-4764-8e40-095f3b6bbb27
-- title:
--   BookProof.ConformalFiberDeficiency.hasDerivAt_cfLog'
-- statement:
--   BookProof.ConformalFiberDeficiency.hasDerivAt_cfLog'

-- Generated from ChapterConformalFiberDeficiency.lean — theorem BookProof.ConformalFiberDeficiency.hasDerivAt_cfLog'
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

theorem BookProof.ConformalFiberDeficiency.hasDerivAt_cfLog_prime (y : ℝ) :
    HasDerivAt cfLog' (((cfP'' y : ℝ) : ℂ) + Complex.I * ((-Real.exp (-y) : ℝ) : ℂ)) y := by sorry
