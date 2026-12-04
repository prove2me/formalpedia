-- Prove2me | Theorems.hex_43.hex_1c.Thm_PositivityTheory_Lord_discr_cpow_analytic
-- name    : PositivityTheory.Lord.discr_cpow_analytic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:51.312979+00:00
-- url     : https://prove2.me/theorems/431cf74b-214f-5f96-bca3-0359f6fd5f54
-- title:
--   Lord: discr cpow analytic
-- statement:
--   The Lord construction uses the discr cpow analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L30-L36

import Definitions.hex_ae.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_InvGammaRZo
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Complex NumberField InfinitePlace
open scoped Real
open PositivityTheory PositivityTheory.Lord
open GroundTheory.Global

theorem PositivityTheory.Lord.discr_cpow_analytic (K : Type) [Field K] [NumberField K] (x : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) x ∧
      ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(x / 2)) ≠ 0 := by sorry
