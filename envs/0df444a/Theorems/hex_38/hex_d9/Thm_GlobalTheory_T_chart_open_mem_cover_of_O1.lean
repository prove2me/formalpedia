-- Prove2me | Theorems.hex_38.hex_d9.Thm_GlobalTheory_T_chart_open_mem_cover_of_O1
-- name    : GlobalTheory.T.chart_open_mem_cover_of_O1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:39.993376+00:00
-- url     : https://prove2.me/theorems/38d9fe4f-5da4-5acc-966a-b348bd1532c8
-- title:
--   T: chart open mem cover of O1
-- statement:
--   The T construction uses the chart open mem cover of O1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartOpenMemCoverOfO1Statement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartOpenMemCoverOfO1Statement.lean#L8-L10

import Mathlib
import Definitions.hex_98.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1
import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_open_mem_cover_of_O1 : ∀ {K : Type} [Field K] {X : Scheme.{0}} (D : E.LineData X) (N : ℕ) (i : X ⟶ PSpace K N),
    IsTautologicalLineAt D N i → ∀ j, wch i j ∈ 𝒱D D := by sorry
