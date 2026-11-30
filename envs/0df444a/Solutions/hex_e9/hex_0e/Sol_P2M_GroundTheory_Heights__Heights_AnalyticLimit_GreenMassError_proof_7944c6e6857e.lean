-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_proof_7944c6e6857e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:05.64113+00:00
-- url     : https://prove2.me/submissions/ad747317-1b08-4819-a35e-caf2f539fa41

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
import Theorems.hex_3b.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_logPow_div_23d2f39c4ab3
import Theorems.hex_f3.hex_46.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_nearBound_0ff4a8ade393
import Theorems.hex_e6.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd
import Theorems.hex_a2.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50
import Theorems.hex_f2.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GreenMassError
theorem _root_.solution : GreenMassError.Statement := by
  intro D W _ _ _ S a ha δ hδ
  have hK := GreenMassError.tendsto_nearBound S.C
  have hL := GreenMassError.tendsto_logPow_div
  have hW : Tendsto (fun t₀ => GreenMassError.nearBound S.C t₀ *
      mInt S.A (mixedForms S.Om.pot S.th a) (fun _ => 1) +
      |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1 + 1) / ell t₀))) (𝓝[>] 0) (𝓝 0) := by
    have := (hK.mul_const (mInt S.A (mixedForms S.Om.pot S.th a) (fun _ => 1))).add
      (((hL (D + 1 + 1)).const_mul |S.CE|).const_mul |S.C₁|)
    simpa using this
  have hDv : Tendsto (fun t₀ => ∑ k, (S.mult k : ℝ) * (GreenMassError.nearBound S.C t₀ *
      mInt (S.B k) (restrictForms (S.comp k) (restForms S.Om.pot S.th a)) (fun _ => 1) +
        |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1) / ell t₀)))) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun k _ =>
      ((hK.mul_const (mInt (S.B k) (restrictForms (S.comp k) (restForms S.Om.pot S.th a))
        (fun _ => 1))).add (((hL (D + 1)).const_mul |S.CE|).const_mul |S.C₁|)).const_mul
        (S.mult k : ℝ)
    simpa using this
  have hev := (hW.eventually (gt_mem_nhds hδ)).and ((hDv.eventually (gt_mem_nhds hδ)).and
    (tendsto_ell.eventually_ge_atTop (Real.exp 1)))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨u / 2, by linarith, fun t₀ t ht htt hτ h0 => ?_⟩
  have hmem : t₀ ∈ Set.Ioo 0 u := ⟨ht.trans_le htt, by linarith⟩
  obtain ⟨h1, h2, he⟩ := hsub hmem
  exact ⟨(GreenMassError.errW_le S a ha ht htt h0 he).trans h1.le,
    (GreenMassError.errDiv_le S a ha ht htt h0 he).trans h2.le⟩
end GreenMassError
end GroundTheory.Heights₂.Heights.AnalyticLimit
