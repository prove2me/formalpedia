-- Prove2me | Theorems.hex_3c.hex_cd.Thm_PositivityTheory_HtPt_Cb_add_act
-- name    : PositivityTheory.HtPt.Cb.add_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:59:32.356593+00:00
-- url     : https://prove2.me/theorems/3ccd9152-f355-569b-a793-2200ce2a9ef0
-- title:
--   Cb: add act
-- statement:
--   The Cb construction uses the add act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L136-L139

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
variable (G : FGLaw R d) {x y z : Pt R n d}
variable {G} {O : Type} [CommRing O] (A : OAct O G)

theorem PositivityTheory.HtPt.Cb.add_act (a b : O) (hx : Z x) :
    comp1 (A.act (a + b)) x = G.add (comp1 (A.act a) x) (comp1 (A.act b) x) := by sorry
