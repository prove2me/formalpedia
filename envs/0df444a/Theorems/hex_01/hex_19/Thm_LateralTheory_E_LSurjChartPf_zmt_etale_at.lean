-- Prove2me | Theorems.hex_01.hex_19.Thm_LateralTheory_E_LSurjChartPf_zmt_etale_at
-- name    : LateralTheory.E.LSurjChartPf.zmt_etale_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:47.749991+00:00
-- url     : https://prove2.me/theorems/01192fc7-f3a6-5d1f-9249-406b76557fdd
-- title:
--   LSurj Chart Pf: zmt etale at
-- statement:
--   The LSurj Chart Pf construction uses the zmt etale at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts.lean#L8-L12

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.LSurjChartPf.zmt_etale_at (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.Etale A A']
    (q : Ideal A') [q.IsPrime] :
    ∃ S' : Subalgebra A A', S'.toSubmodule.FG ∧ ∃ r : S',
      r.1 ∉ q ∧ Function.Bijective (Localization.awayMap S'.val.toRingHom r) := by sorry
