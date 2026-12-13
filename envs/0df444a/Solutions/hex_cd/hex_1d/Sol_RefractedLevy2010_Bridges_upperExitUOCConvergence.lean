-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperExitUOCConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:14.243579+00:00
-- url     : https://prove2.me/submissions/0a9e1092-bcc8-4803-855f-339e4d57501d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3f.hex_25.Thm_RefractedLevy2010_Bridges_approxUpperClockSandwich
import Theorems.hex_7f.hex_b5.Thm_RefractedLevy2010_Bridges_integralEventualSandwich
import Theorems.hex_d8.hex_7e.Thm_RefractedLevy2010_Bridges_exponentialClockTruncation

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 450000

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUOC : UniformOnCompacts P Un U) (q a : ℝ) (hq : 0 < q)
    (hU : ∀ b, Measurable (upper U b)) (hUn : ∀ n, Measurable (upper (Un n) a))
    (hA : ContinuousAt (fun b => exitValue P q (upper U b) Set.univ) a) :
    Tendsto (fun n => exitValue P q (upper (Un n) a) Set.univ)
      atTop (𝓝 (exitValue P q (upper U a) Set.univ)) := by
  let g (T : ℝ≥0∞) := if T < ∞ then Real.exp (-q*T.toReal) else 0
  let E (b : ℝ) := ∫ ω, g (upper U b ω) ∂P
  let f (n : ℕ) (ω : Ω) := g (upper (Un n) a ω)
  have hGM : Measurable g := ((measurable_const.mul measurable_id.ennreal_toReal).exp).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const
  have hf : ∀ n, Measurable (f n) := fun n => hGM.comp (hUn n)
  have hGB (T : ℝ≥0∞) : 0 ≤ g T ∧ g T ≤ 1 := by
    have H := Bridges.exponentialClockTruncation q hq.le 0 T
    exact ⟨H.1,H.2.1.trans H.2.2.1⟩
  have hEq (V : ℝ≥0 → Ω → ℝ) (b : ℝ) :
      exitValue P q (upper V b) Set.univ = ∫ ω, g (upper V b ω) ∂P := by
    simp only [exitValue,g,mem_univ,true_and]
  simp_rw [hEq] at hA ⊢
  change Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (E a))
  change ContinuousAt E a at hA
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp hA (η/4) (by positivity)
  let ε := d/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε < d := by dsimp [ε]; linarith
  have hplus : |E (a+ε)-E a| < η/4 := by
    simpa only [Real.dist_eq] using hnear (x := a+ε) (by
      simpa only [Real.dist_eq,add_sub_cancel_left,abs_of_pos hε] using hεd)
  have hminus : |E (a-ε)-E a| < η/4 := by
    simpa only [Real.dist_eq] using hnear (x := a-ε) (by
      rw [Real.dist_eq,show a-ε-a = -ε by ring,abs_neg,abs_of_pos hε]
      exact hεd)
  have hK₀ : ∀ᶠ x : ℝ in atBot, Real.exp x < η/4 :=
    (tendsto_order.mp Real.tendsto_exp_atBot).2 _ (by positivity)
  obtain ⟨k,hk,heK⟩ := ((eventually_lt_atBot (0 : ℝ)).and hK₀).exists
  let K : ℝ≥0 := (-k/q).toNNReal
  let e := Real.exp (-q*(K : ℝ))
  have he : e < η/4 := by
    have hK : (K : ℝ) = -k/q := Real.coe_toNNReal _ (div_nonneg (neg_nonneg.mpr hk.le) hq.le)
    change Real.exp (-q*(K : ℝ)) < _
    rw [hK,show -q*(-k/q)=k from by field_simp]
    exact heK
  let c (T : ℝ≥0∞) := Real.exp (-q*(min T (K : ℝ≥0∞)).toReal)
  have hcM : Measurable c :=
    (measurable_const.mul (measurable_id.min measurable_const).ennreal_toReal).exp
  have hcA : Antitone c := by
    intro S T hST
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hq.le)
    exact ENNReal.toReal_mono ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
      (min_le_min_right _ hST)
  have hC (T : ℝ≥0∞) : 0 ≤ g T ∧ g T ≤ c T ∧ c T ≤ 1 ∧ c T - g T ≤ e :=
    Bridges.exponentialClockTruncation q hq.le K T
  let L (ω : Ω) := max 0 (c (upper U (a+ε) ω)-e)
  let R (ω : Ω) := c (upper U (a-ε) ω)
  have hLM : Measurable L := measurable_const.max ((hcM.comp (hU _)).sub_const e)
  have hRM : Measurable R := hcM.comp (hU _)
  have hLR (ω : Ω) : 0 ≤ L ω ∧ L ω ≤ R ω ∧ R ω ≤ 1 := by
    have hClock : upper U (a-ε) ω ≤ upper U (a+ε) ω := by
      apply le_iInf₂
      intro t ht
      have hh : a-ε < U t ω := by linarith [ht.2]
      exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,hh⟩)
    refine ⟨le_max_left _ _,max_le ((hC _).1.trans (hC _).2.1)
      ((sub_le_self _ (Real.exp_pos _).le).trans (hcA hClock)), (hC _).2.2.1⟩
  have hSand : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, L ω ≤ f n ω ∧ f n ω ≤ R ω := by
    filter_upwards [hUOC K] with ω hω
    obtain ⟨N,hN⟩ := hω ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hleft,hright⟩ := Bridges.approxUpperClockSandwich U (Un n) ω K a ε
      (fun t ht => (hN n hn t ht).le)
    have hCL : c (upper U (a+ε) ω) ≤ c (upper (Un n) a ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (ENNReal.toReal_mono ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne hright)
        (neg_nonpos.mpr hq.le))
    have hCR : c (upper (Un n) a ω) ≤ R ω :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (ENNReal.toReal_mono ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne hleft)
        (neg_nonpos.mpr hq.le))
    refine ⟨max_le (hC _).1 ?_, (hC _).2.1.trans hCR⟩
    have hh := (hC (upper (Un n) a ω)).2.2.2
    change _ ≤ g (upper (Un n) a ω)
    linarith
  have hLB (ω : Ω) : g (upper U (a+ε) ω)-e ≤ L ω :=
    (sub_le_sub_right (hC _).2.1 _).trans (le_max_right _ _)
  have hRB (ω : Ω) : R ω ≤ g (upper U (a-ε) ω)+e := by
    linarith [(hC (upper U (a-ε) ω)).2.2.2]
  have hbI (b : ℝ) : Integrable (fun ω => g (upper U b ω)) P :=
    (integrable_const (1 : ℝ)).mono (hGM.comp (hU b)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (hGB _).1]
        using (hGB (upper U b ω)).2)
  have hLi : Integrable L P := (integrable_const (1 : ℝ)).mono hLM.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hLR ω).1,abs_one] using
        ((hLR ω).2.1.trans (hLR ω).2.2))
  have hRi : Integrable R P := (integrable_const (1 : ℝ)).mono hRM.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      have H : 0 ≤ R ω := (hLR ω).1.trans (hLR ω).2.1
      simpa only [Real.norm_eq_abs,abs_of_nonneg H,abs_one] using (hLR ω).2.2)
  have hL' := integral_mono ((hbI (a+ε)).sub (integrable_const e)) hLi hLB
  have hR' := integral_mono hRi ((hbI (a-ε)).add (integrable_const e)) hRB
  change (∫ ω, g (upper U (a+ε) ω)-e ∂P) ≤ _ at hL'
  change _ ≤ (∫ ω, g (upper U (a-ε) ω)+e ∂P) at hR'
  rw [integral_sub (hbI _) (integrable_const _)] at hL'
  rw [integral_add (hbI _) (integrable_const _)] at hR'
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hL' hR'
  change E (a+ε)-e ≤ _ at hL'
  change _ ≤ E (a-ε)+e at hR'
  filter_upwards [Bridges.integralEventualSandwich P f L R hf hLM hRM
    (fun _ _ => hGB _) hLR hSand (η/4) (by positivity)] with n hN
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_lt.mp hplus).1,(abs_lt.mp hminus).2]
