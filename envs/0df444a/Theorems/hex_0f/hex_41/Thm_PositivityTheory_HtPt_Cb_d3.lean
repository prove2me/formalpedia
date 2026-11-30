-- Prove2me | Theorems.hex_0f.hex_41.Thm_PositivityTheory_HtPt_Cb_d3
-- name    : PositivityTheory.HtPt.Cb.d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:23:28.006066+00:00
-- url     : https://prove2.me/theorems/0f41d663-802a-5fee-b0ed-9c0f840ba5c8
-- title:
--   Cb: d3
-- statement:
--   The Cb construction uses the d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L166-L170

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}

theorem PositivityTheory.HtPt.Cb.d3 {x y z : Pt R n d} (hx : Z x) (hy : Z y) (hz : Z z) (f : PS R 3 d) (v : Fin n × Fin d) :
    pderiv R v (ev ![x, y, z] f) = ∑ c, ev ![x, y, z] (pderiv R ((0 : Fin 3), c) f) * pderiv R v (x c) +
      ∑ c, ev ![x, y, z] (pderiv R ((1 : Fin 3), c) f) * pderiv R v (y c) +
      ∑ c, ev ![x, y, z] (pderiv R ((2 : Fin 3), c) f) * pderiv R v (z c) := by sorry
