-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_continuous_gap_a40bfac33268
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:21:14.927315+00:00
-- url     : https://prove2.me/submissions/e1b828fa-adb6-40c5-b5dc-138a498877a7

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution (S : UIData D W) (a : ℕ) (ha : a < D + 1) {t₀ t : ℝ} (ht : 0 < t)
    (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) : Continuous (S.gap a ha t₀ t) := by
  have ht0 : 0 < t₀ := ht.trans_le htt
  have h0t : S.ell₀ ≤ ell t :=
    h0.trans (Real.log_le_log (inv_pos.2 ht0) (inv_anti₀ ht htt))
  have c0 := ReciprocityTheory.AnForm.M.PLAux.smooth_continuous (S.form ⟨a, ha⟩ t₀ ht0 h0).2
  have c1 := ReciprocityTheory.AnForm.M.PLAux.smooth_continuous (S.form ⟨a, ha⟩ t ht h0t).2
  exact (c0.add continuous_const).sub c1
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
