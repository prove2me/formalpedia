-- Prove2me | Theorems.hex_31.hex_a1.Thm_LateralTheory_EtaleTrace_Cov_ChartRing_of
-- name    : LateralTheory.EtaleTrace.Cov.ChartRing_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:41:08.677631+00:00
-- url     : https://prove2.me/theorems/31a1a5ea-f2b4-5c9d-a60a-03746b5a7079
-- title:
--   Cov: Chart Ring of
-- statement:
--   The Cov construction uses the Chart Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfRing.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfRing.lean#L50-L63

import Definitions.hex_6c.hex_dd.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPf
import Definitions.hex_ad.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.ChartRing_of (h : SectOfLoc) : ChartRing := by sorry
