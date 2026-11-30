-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.expS_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:24.98189+00:00
-- url     : https://prove2.me/submissions/f1a46cbc-08fc-40f2-a730-d1e840f350d3

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
variable {k : Type} [CommRing k] {g m n : ℕ} {O : Type} [CommRing O]
namespace GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
theorem _root_.solution [Algebra ℚ k] : FB.expS k (0 : PS k n g) = 1 := by
  ext e
  rw [FB.expS, PowerSeries.coeff_subst PowerSeries.HasSubst.zero, finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro j hj
    simp [zero_pow hj]
end GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
