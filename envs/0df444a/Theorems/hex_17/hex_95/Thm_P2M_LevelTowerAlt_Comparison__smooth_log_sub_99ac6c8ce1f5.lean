-- Prove2me | Theorems.hex_17.hex_95.Thm_P2M_LevelTowerAlt_Comparison__smooth_log_sub_99ac6c8ce1f5
-- name    : P2M_LevelTowerAlt_Comparison__smooth_log_sub_99ac6c8ce1f5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:05.497828+00:00
-- url     : https://prove2.me/theorems/17958fd3-ee52-4e21-a96c-3cc9aaef5f52
-- title:
--   P2 M Level Tower Alt Comparison  smooth log sub 99ac6c8ce1f5: P2 M Level Tower Alt Comparison  smooth log sub 99ac6c8ce1f5
-- statement:
--   The P2 M Level Tower Alt Comparison  smooth log sub 99ac6c8ce1f5 construction uses the P2 M Level Tower Alt Comparison  smooth log sub 99ac6c8ce1f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SmoothLogSub.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SmoothLogSub.lean#L25-L36

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_9b.hex_d0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviShift
import Definitions.hex_e9.hex_14.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_OneSlot
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_d3.hex_13.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SmoothLogSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P B : Ideal (MRing J)} {e : ℕ}

theorem P2M_LevelTowerAlt_Comparison__smooth_log_sub_99ac6c8ce1f5 (R : AnLogRes P B e) {A A' : HermLine J} (h : A.a = A'.a) (hA : IsSmoothHerm A)
    (hA' : IsSmoothHerm A') : R.A.Smooth fun y => Real.log (A.h (R.lift y y)) - Real.log (A'.h (R.lift y y)) := by sorry

alias «LevelTowerAlt».«Comparison₂».«smooth_log_sub» := P2M_LevelTowerAlt_Comparison__smooth_log_sub_99ac6c8ce1f5
