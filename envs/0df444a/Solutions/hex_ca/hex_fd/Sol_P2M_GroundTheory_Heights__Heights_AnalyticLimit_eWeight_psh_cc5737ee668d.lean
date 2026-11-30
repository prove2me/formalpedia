-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_psh_cc5737ee668d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:37.113867+00:00
-- url     : https://prove2.me/submissions/a7aec3dd-5327-480a-8d68-edd0285f58cd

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
import Theorems.hex_16.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_rSec_chart_6129b8f3e86f
import Theorems.hex_27.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_kaehler_nonneg_42ca53d2dcb4
import Theorems.hex_e6.hex_97.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_eventually_const_73be987524a3
import Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
import Theorems.hex_dd.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_levi_base_indep_c0ed9c553384
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_36.hex_4e.Thm_ReciprocityTheory_AnForm_M_PLC_two_le_inf
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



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
theorem _root_.solution {A : FinHolAtlas D X} (Om : KaehlerForm A) {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ (k : Fin A.n) (y : Fin D → ℂ), y ∈ (A.chart k).target → ∀ v : Fin D → ℂ,
        2 * c₀ * levi (L.φ ((A.chart k).symm y) ∘ (A.chart k).symm) y v ≤
          levi (Om.pot.φ ((A.chart k).symm y) ∘ (A.chart k).symm) y v) (l : ℝ) :
    IsPsh A (potForm Om.pot (eWeight L s c₀ l)) := by
  obtain ⟨hcd, -⟩ := (regMax_thm (Fin 2)).1 1 one_pos
  intro x k y hy v
  have hyO : y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' Om.pot.U x := ⟨hy.1, hy.2.1⟩
  set q := (A.chart k).symm y with hqdef
  have ht : Tendsto (A.chart k).symm (𝓝 y) (𝓝 q) := (A.chart k).continuousAt_symm hy.1
  have hO2 : ContDiffAt ℝ 2 (Om.pot.φ x ∘ (A.chart k).symm) y :=
    ((Om.isPot.1 x k).contDiffAt (((A.chart k).isOpen_inter_preimage_symm
      (Om.pot.isOpen_U x)).mem_nhds hyO)).of_le ReciprocityTheory.AnForm.A.two_le_inf
  have hOnn := levi_kaehler_nonneg Om x k hyO v
  show 0 ≤ levi (fun y' => Om.pot.φ x ((A.chart k).symm y') +
    eWeight L s c₀ l ((A.chart k).symm y')) y v
  by_cases hq : q ∈ secOpen s
  · have hU : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' secOpen s) :=
      (A.chart k).isOpen_inter_preimage_symm (isOpen_secOpen hL hs)
    set u : Fin 2 → (Fin D → ℂ) → ℝ := fun j y' => eWeightPair L s c₀ l ((A.chart k).symm y') j
      with hudef
    have hu : ∀ j, ContDiffOn ℝ 2 (u j) ((A.chart k).target ∩ (A.chart k).symm ⁻¹' secOpen s) := by
      intro j
      fin_cases j
      · intro y' hy'
        exact ((contDiffAt_const.mul (rSec_chart hL hs k hy'.1 hy'.2).1).neg.of_le
          ReciprocityTheory.AnForm.A.two_le_inf).contDiffWithinAt
      · exact contDiffOn_const
    have hh : ContDiffAt ℝ 2 (fun y' => regMax 1 (fun j => u j y')) y :=
      (hcd.of_le ReciprocityTheory.AnForm.A.two_le_inf).contDiffAt.comp y (contDiffAt_pi.2 fun j =>
        (hu j).contDiffAt (hU.mem_nhds ⟨hy.1, hq⟩))
    have hev : (fun y' => Om.pot.φ x ((A.chart k).symm y') +
        eWeight L s c₀ l ((A.chart k).symm y')) =ᶠ[𝓝 y]
        fun y' => ((Om.pot.φ x ∘ (A.chart k).symm) y' + 1 * regMax 1 (fun j => u j y')) + (-1) := by
      filter_upwards [ht.eventually ((isOpen_secOpen hL hs).mem_nhds hq)] with y' hy'
      have hy'' : (A.chart k).symm y' ∈ secOpen s := hy'
      simp only [Function.comp, eWeight, if_pos hy'', hudef]
      ring
    have hg := regMaxLevi_thm D (Fin 2) 1 _ u hU one_pos hu y ⟨hy.1, hq⟩ v
      (-levi (Om.pot.φ x ∘ (A.chart k).symm) y v) fun j => ?_
    · rw [levi_congr hev v, levi_add_const, levi_add_smul 1 hO2 hh v]
      linarith
    · fin_cases j
      · show -levi (Om.pot.φ x ∘ (A.chart k).symm) y v ≤
          levi (fun y' => -(c₀ * rSec L s ((A.chart k).symm y'))) y v
        have hF := rSec_chart hL hs k hy.1 hq
        have e1 : (fun y' => -(c₀ * rSec L s ((A.chart k).symm y'))) =
            fun y' => (0 : ℝ) + (-c₀) * (rSec L s ∘ (A.chart k).symm) y' := by
          funext y'
          simp only [Function.comp]
          ring
        have hb := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe.levi_base_indep Om.isPot
          (ψ := A.chart k) (fun m => ⟨A.holo m k, A.holo k m⟩) (x := x) (x' := q) (p := q)
          hy.2.1 (Om.pot.mem_U q) ((A.chart k).map_target hy.1) v
        rw [hqdef, (A.chart k).right_inv hy.1] at hb
        have h1 := levi_add_smul (f := fun _ : Fin D → ℂ => (0 : ℝ))
          (g := rSec L s ∘ (A.chart k).symm) (-c₀) contDiffAt_const
          (hF.1.of_le ReciprocityTheory.AnForm.A.two_le_inf) v
        rw [e1, h1, levi_const, hF.2 v, hb]
        have := hc k y hy.1 v
        linarith
      · show -levi (Om.pot.φ x ∘ (A.chart k).symm) y v ≤ levi (fun _ => -l) y v
        rw [levi_const]
        linarith
  · have hev : (fun y' => Om.pot.φ x ((A.chart k).symm y') +
        eWeight L s c₀ l ((A.chart k).symm y')) =ᶠ[𝓝 y]
        fun y' => (Om.pot.φ x ∘ (A.chart k).symm) y' + (-l - 1) := by
      filter_upwards [ht.eventually (eWeight_eventually_const hL hs hc₀ l hq)] with y' hy'
      simp only [Function.comp] at hy' ⊢
      rw [hy']
    rw [levi_congr hev v, levi_add_const]
    exact hOnn
end GroundTheory.Heights₂.Heights.AnalyticLimit
