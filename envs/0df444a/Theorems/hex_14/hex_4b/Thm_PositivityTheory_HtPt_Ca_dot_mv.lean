-- Prove2me | Theorems.hex_14.hex_4b.Thm_PositivityTheory_HtPt_Ca_dot_mv
-- name    : PositivityTheory.HtPt.Ca.dot_mv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:24:59.901177+00:00
-- url     : https://prove2.me/theorems/144b834f-43e4-489c-b1d8-0400385c9bbb
-- title:
--   Ca: dot mv
-- statement:
--   The Ca construction uses the dot mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L147-L148

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]

theorem PositivityTheory.HtPt.Ca.dot_mv (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) : M.mulVec u ⬝ᵥ v = u ⬝ᵥ M.transpose.mulVec v := by sorry
