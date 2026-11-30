-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:07:20.914889+00:00
-- url     : https://prove2.me/submissions/427e7cce-9342-4797-9ec6-ab91e4ae9235

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard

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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
variable {E : Type} [Field E] [NumberField E] {k : Type} [Field k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution [IsCMField E] (τ : E →+* k) : BalancedFrameGauge.conjType E τ = BiadditiveBalancedSeries.conjEmb τ := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
