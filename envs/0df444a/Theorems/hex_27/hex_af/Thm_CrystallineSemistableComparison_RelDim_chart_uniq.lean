-- Prove2me | Theorems.hex_27.hex_af.Thm_CrystallineSemistableComparison_RelDim_chart_uniq
-- name    : CrystallineSemistableComparison.RelDim.chart_uniq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:09.607391+00:00
-- url     : https://prove2.me/theorems/27afc52f-0721-44bc-980e-3acb7e782a4f
-- title:
--   Rel Dim: chart uniq
-- statement:
--   The Rel Dim construction uses the chart uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L46-L57

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.RelDim.chart_uniq {n m : ℕ} {x : X} (hn : Chart f n x) (hm : Chart f m x) : n = m := by sorry
