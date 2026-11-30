-- Prove2me | solution 1 for LevelTowerAlt.Bdd.PH.const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:54:17.976585+00:00
-- url     : https://prove2.me/submissions/eedddf0f-cac3-4604-ab47-681f9a894048

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd
namespace LevelTowerAlt.Bdd
namespace PH
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → ℝ} {v : Fin n → ℂ} (hf : PH f v) (c : ℝ) :
    PH (fun u => c * f u) v := by
  obtain ⟨F, hF, h1⟩ := hf
  refine ⟨fun u => (c : ℂ) * F u, analyticAt_const.mul hF, ?_⟩
  filter_upwards [h1] with u a
  rw [a, Complex.re_ofReal_mul]
end PH
end LevelTowerAlt.Bdd
