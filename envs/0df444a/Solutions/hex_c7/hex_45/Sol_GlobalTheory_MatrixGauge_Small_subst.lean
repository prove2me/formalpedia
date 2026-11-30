-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.Small.subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:00:54.850934+00:00
-- url     : https://prove2.me/submissions/fa3492f6-ed70-423f-9687-df40c85f9be6

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_74.hex_28.Thm_GlobalTheory_MatrixGauge_Small_congr
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_MatrixGauge_IsBase_gp
import Theorems.hex_e2.hex_5d.Thm_GlobalTheory_QuadDeriv_map_ev
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_87.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_expS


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.MatrixGauge
variable (R : Type) [CommRing R] {d : ℕ} {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {m : ℕ}
variable {R}
namespace GlobalTheory.MatrixGauge
namespace Small
theorem _root_.solution {l : ℕ} {V : Fin l → Pt k m d} (hV : ∀ j, IsBase R (V j)) {f : PS k l d}
    (hf : Small R f) : Small R (ev V f) := by
  obtain ⟨f0, w, w1, hw⟩ := hf
  have hV' : ∀ j, GP (V j) := fun j => (hV j).gp
  choose a ha e using hV
  refine ⟨gt_const_ev V hV' f f0, ev a w, by rw [gt_const_ev_eq a ha, w1], ?_⟩
  rw [← gt_ev_expS V hV' f f0, ← hw, FB.toK, QuadDeriv.map_ev _ _ ha]
  congr 1
  funext j
  exact (e j).symm
end Small
end GlobalTheory.MatrixGauge
