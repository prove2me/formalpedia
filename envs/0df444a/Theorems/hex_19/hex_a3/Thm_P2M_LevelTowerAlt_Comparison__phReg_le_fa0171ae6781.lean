-- Prove2me | Theorems.hex_19.hex_a3.Thm_P2M_LevelTowerAlt_Comparison__phReg_le_fa0171ae6781
-- name    : P2M_LevelTowerAlt_Comparison__phReg_le_fa0171ae6781
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:08.347226+00:00
-- url     : https://prove2.me/theorems/19a35429-263c-52be-9ca7-20ba30e49877
-- title:
--   P2 M Level Tower Alt Comparison  ph Reg le fa0171ae6781: P2 M Level Tower Alt Comparison  ph Reg le fa0171ae6781
-- statement:
--   The P2 M Level Tower Alt Comparison  ph Reg le fa0171ae6781 construction uses the P2 M Level Tower Alt Comparison  ph Reg le fa0171ae6781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L46-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MolliLeOfLe.lean#L46-L102

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_bd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBounds
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_a4.hex_df.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MolliLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.A (Mollifier molli coordDiv)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_LevelTowerAlt_Comparison__phReg_le_fa0171ae6781 [CompactSpace X] [T2Space X] (R : RegChartData A) (ρ : Mollifier D) (Kt : ℝ → ℝ)
    (hK : Tendsto Kt (𝓝[>] 0) atTop) {V K' : Set X} {g : X → ℝ} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hph : ∀ x ∈ V ∩ R.Yo, g x = R.ph x) (hK'V : K' ⊆ V) (hK' : IsCompact K') (j : Fin R.N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K', x ∈ R.mid j → R.phReg ρ (Kt t) t j x ≤ g x + ε := by sorry

alias «LevelTowerAlt».«Comparison₂».«phReg_le» := P2M_LevelTowerAlt_Comparison__phReg_le_fa0171ae6781
