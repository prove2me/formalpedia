-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_rSec_local_d29f93009cf4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:13.721327+00:00
-- url     : https://prove2.me/submissions/44805110-4bd5-4dd4-94c7-c0d021c5f0ae

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEWeight
import Theorems.hex_5b.hex_30.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_full_6c7970ef4215
import Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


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
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic levi_zero)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm tmax le_tmax tmax_le)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh logNormSec)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ} (hL : IsPotential A L)
    (hs : IsSection A L s) {q : X} (hq : q ∈ secOpen s) :
    ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ V ⊆ L.U q ∧ ∃ G : X → ℂ, A.HoloOn V G ∧
      ∀ z ∈ V, rSec L s z = Real.exp 1 - 2 * (G z).re + 2 * L.φ q z := by
  have hW : IsOpen (L.U q ∩ secOpen s) := (L.isOpen_U q).inter (isOpen_secOpen hL hs)
  have hg : A.HoloOn (L.U q ∩ secOpen s) (s q) := fun j =>
    (hs.1 q j).mono fun y hy => ⟨hy.1, hy.2.1⟩
  have hne : ∀ z ∈ L.U q ∩ secOpen s, s q z ≠ 0 := by
    intro z hz h0
    have h := hs.2 z q z ⟨L.mem_U z, hz.1⟩
    rw [h0, norm_zero, zero_mul] at h
    exact hz.2 (norm_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (Real.exp_ne_zero _)))
  obtain ⟨V, hV, hqV, hVW, G, hG, hEq⟩ :=
    LogNormHolo.full D A _ (s q) hW hg hne q ⟨L.mem_U q, hq⟩
  refine ⟨V, hV, hqV, fun z hz => (hVW hz).1, G, hG, fun z hz => ?_⟩
  have h := hs.2 z q z ⟨L.mem_U z, (hVW hz).1⟩
  unfold rSec logNormSec
  rw [h, Real.log_mul (norm_ne_zero_iff.2 (hne z (hVW hz))) (Real.exp_ne_zero _), Real.log_exp,
    hEq z hz]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit
