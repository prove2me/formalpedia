-- Prove2me | Theorems.hex_3b.hex_d4.Thm_GlobalTheory_SecondLawGauge_pderiv_ev_fst
-- name    : GlobalTheory.SecondLawGauge.pderiv_ev_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:55.504276+00:00
-- url     : https://prove2.me/theorems/3bd423f4-46dd-4338-a852-51472d39895e
-- title:
--   Second Law Gauge: pderiv ev fst
-- statement:
--   The Second Law Gauge construction uses the pderiv ev fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/GermEvGermEvThreePoints.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/GermEvGermEvThreePoints.lean#L66-L78

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvGermEvThreePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.SecondLawGauge
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.SecondLawGauge.pderiv_ev_fst {n : ℕ} (a : Fin n) (y : Pt k n d) (hy : GP y) (i : Fin d)
    (h : ∀ l, pderiv k (a, i) (y l) = 0) (f : PS k 2 d) :
    pderiv k (a, i) (ev ![pt k d a, y] f) = ev ![pt k d a, y] (pderiv k ((0 : Fin 2), i) f) := by sorry
