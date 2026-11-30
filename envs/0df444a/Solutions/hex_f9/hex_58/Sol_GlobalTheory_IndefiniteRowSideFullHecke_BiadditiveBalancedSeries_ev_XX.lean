-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.ev_XX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:21:46.522805+00:00
-- url     : https://prove2.me/submissions/120f1314-3b07-400c-b1a7-3d628babbc76

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul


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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
omit [CharZero k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
theorem _root_.solution (a b : Pt k n d) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (i j : Fin d) :
    ev ![a, b] (X ((0 : Fin 2), i) * X ((1 : Fin 2), j) : PS k 2 d) = a i * b j := by
  have h : ∀ (l : Fin 2) (m : Fin d), constantCoeff ((![a, b] : Fin 2 → Pt k n d) l m) = 0 := by
    intro l m; fin_cases l; exacts [ha m, hb m]
  rw [ev_mul _ h, ev_X _ h, ev_X _ h]
  rfl
end GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
