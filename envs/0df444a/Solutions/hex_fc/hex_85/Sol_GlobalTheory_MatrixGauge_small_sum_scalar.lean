-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.small_sum_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:24.156539+00:00
-- url     : https://prove2.me/submissions/7e584702-6f21-48cd-9c1b-a49522906af0

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_74.hex_28.Thm_GlobalTheory_MatrixGauge_Small_congr
import Theorems.hex_53.hex_85.Thm_GlobalTheory_MatrixGauge_Small_neg
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_MatrixGauge_IsBase_gp
import Theorems.hex_b8.hex_b1.Thm_GlobalTheory_MatrixGauge_IsBase_act
import Theorems.hex_2f.hex_51.Thm_GlobalTheory_MatrixGauge_IsBase_add
import Theorems.hex_4b.hex_1e.Thm_GlobalTheory_MatrixGauge_add_act
import Theorems.hex_e6.hex_5b.Thm_GlobalTheory_MatrixGauge_small_add_right
import Theorems.hex_48.hex_88.Thm_GlobalTheory_FramePull_ExpIntegral_add
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_FramePull_ExpIntegral_neg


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
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {B : FB R d O} {h : PS k 2 d} {m : ℕ}
namespace GlobalTheory.MatrixGauge
theorem _root_.solution (hh : B.IsCanonGauge k h) {ι : Type} (s : Finset ι) (c : ι → O) {P Q : Pt k m d}
    (hP : IsBase R P) (hQ : IsBase R Q) :
    Small R (∑ i ∈ s, ev ![P, comp1 (B.actK k (c i)) Q] h - ev ![P, comp1 (B.actK k (∑ i ∈ s, c i)) Q] h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := small_add_right hh hP (hQ.act B 0) (hQ.act B 0)
    rw [← add_act B 0 0 hQ.gp, add_zero] at this
    refine this.neg.congr ?_
    rw [Finset.sum_empty, Finset.sum_empty]
    ring
  | insert i s hi ih =>
    have := small_add_right hh hP (hQ.act B (c i)) (hQ.act B (∑ i ∈ s, c i))
    rw [← add_act B _ _ hQ.gp] at this
    refine (ih.add this).congr ?_
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    ring
end GlobalTheory.MatrixGauge
