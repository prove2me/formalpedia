-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:09.875538+00:00
-- url     : https://prove2.me/submissions/7c417107-6617-4673-b6e4-43813c870bdc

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
import Theorems.hex_3a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
import Theorems.hex_05.hex_75.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_one_le_exp_one_9805f5061f5d
import Theorems.hex_2b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
import Theorems.hex_bd.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_mixed_745b33b0ccc5
import Theorems.hex_a0.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_mixed_57957a975689
import Theorems.hex_53.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mass_mixed_95f9df43eb21
import Theorems.hex_ec.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_continuous_gap_a40bfac33268
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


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
theorem _root_.solution [CompactSpace W] [T2Space W] (S : UIData D W) (a : ℕ) (ha : a < D + 1)
    {t₀ t : ℝ} (ht : 0 < t) (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) :
    S.errW a ha t₀ t ≤ nearBound S.C t₀ * mInt S.A (mixedForms S.Om.pot S.th a) (fun _ => 1) +
      |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1 + 1) / ell t₀)) := by
  have ht0 : 0 < t₀ := ht.trans_le htt
  have h0t : S.ell₀ ≤ ell t :=
    h0.trans (Real.log_le_log (inv_pos.2 ht0) (inv_anti₀ ht htt))
  have hpot := isPotential_mixed S ht h0t a
  have hg := ReciprocityTheory.AnForm.M.mIntegrableCont S.A _ hpot _ (continuous_gap S a ha ht htt h0)
  have htail := S.tail a (Nat.lt_succ_iff.mp ha) t ht h0t (ell t₀) he
  have key := mInt_le_of_abs_le S.A S.Yo _ hpot (formNonneg_mixed S ht h0t a) S.bd_analytic
    S.bd_interior hg htail.1 (nearBound S.C t₀) |S.C₁|
    (fun x hx => abs_gap_le S a ha ht htt h0 he hx)
  rw [mass_mixed S ht h0t a] at key
  have hℓ : 0 < ell t₀ := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlog : 0 ≤ Real.log (ell t₀) := Real.log_nonneg (one_le_exp_one.trans he)
  have htb : mInt S.A (mixedForms S.Om.pot (S.T t) a)
      ((tail S.Yo S.r (ell t₀)).indicator fun x => Real.log (S.r x)) ≤
      |S.CE| * (Real.log (ell t₀) ^ (D + 1 + 1) / ell t₀) := by
    refine htail.2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (pow_nonneg hlog _) hℓ.le)
  have := mul_le_mul_of_nonneg_left htb (abs_nonneg S.C₁)
  unfold UIData.errW
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
