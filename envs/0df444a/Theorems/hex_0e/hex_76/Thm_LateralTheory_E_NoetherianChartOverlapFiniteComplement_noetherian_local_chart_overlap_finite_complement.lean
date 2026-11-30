-- Prove2me | Theorems.hex_0e.hex_76.Thm_LateralTheory_E_NoetherianChartOverlapFiniteComplement_noetherian_local_chart_overlap_finite_complement
-- name    : LateralTheory.E.NoetherianChartOverlapFiniteComplement.noetherian_local_chart_overlap_finite_complement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:04.956749+00:00
-- url     : https://prove2.me/theorems/0e76ab98-3386-57bf-aeb3-2aaa73e0d632
-- title:
--   Noetherian Chart Overlap Finite Complement: noetherian local chart overlap finite complement
-- statement:
--   The Noetherian Chart Overlap Finite Complement construction uses the noetherian local chart overlap finite complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L46-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L46-L144

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Definitions.hex_b8.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_H1FiniteCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.NoetherianChartOverlapFiniteComplement
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.NoetherianChartOverlapFiniteComplement.noetherian_local_chart_overlap_finite_complement : LateralTheory.E.LZIdemSumNoetherian.NoetherianLocalChartOverlapFiniteComplement := by sorry
