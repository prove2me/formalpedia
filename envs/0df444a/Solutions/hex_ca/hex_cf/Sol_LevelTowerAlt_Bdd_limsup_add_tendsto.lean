-- Prove2me | solution 1 for LevelTowerAlt.Bdd.limsup_add_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:53:20.945945+00:00
-- url     : https://prove2.me/submissions/88c497d1-f357-47a7-b9a2-11bcdd70bb2f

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
theorem _root_.solution {α : Type} {l : Filter α} [l.NeBot] {q g : α → ℝ} {a C : ℝ} (hq : Tendsto q l (𝓝 a))
    (hg : ∀ᶠ x in l, |g x| ≤ C) : limsup (fun x => q x + g x) l = a + limsup g l := by
  have g1 : IsBoundedUnder (· ≤ ·) l g := isBoundedUnder_of_eventually_le (hg.mono fun x h => (abs_le.1 h).2)
  have g2 : IsCoboundedUnder (· ≤ ·) l g :=
    isCoboundedUnder_le_of_eventually_le l (hg.mono fun x h => (abs_le.1 h).1)
  refine le_antisymm ?_ ?_
  · have := limsup_add_le hq.isBoundedUnder_ge hq.isBoundedUnder_le g2 g1
    rwa [hq.limsup_eq] at this
  · have := le_limsup_add g1 g2 hq.isBoundedUnder_le hq.isBoundedUnder_ge
    rw [hq.liminf_eq, add_comm, add_comm g q] at this
    exact this
end LevelTowerAlt.Bdd
