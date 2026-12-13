-- Prove2me | solution 1 for KLP2012.Bridges.smoothShiftedRateBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:49.610845+00:00
-- url     : https://prove2.me/submissions/a7b05a1a-19d9-4457-a312-7691c6dc7aca

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_55.hex_58.Thm_KLP2012_Bridges_controlledRiskProcessCadlag
import Theorems.hex_9c.hex_a5.Thm_KLP2012_Bridges_refractionRightContinuousPassage
import Theorems.hex_b4.hex_5c.Thm_KLP2012_Bridges_cashLimitFromClockExhaustion
import Theorems.hex_12.hex_be.Thm_KLP2012_Bridges_cadlagCompactUpperBound
import Theorems.hex_6e.hex_04.Thm_KLP2012_Bridges_compactRateHJBProfile
import Theorems.hex_a9.hex_f2.Thm_KLP2012_Bridges_localSmoothRateBudget
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ x ε : ℝ) (hq : 0 < q) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hε : 0 < ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (a M : ℝ) (ha : 0 < a) (hg0 : ∀ y≤-a,g y=0)
    (hM : ∀ y,0 ≤ g y ∧ g y ≤ M)
    (hHJB : ∀ y ≥ 0,∀ r∈Icc (0:ℝ) δ,
      X.generator g y-q*g y-r*deriv g y+r ≤ 0) :
    strategyValue X q x δ l ≤ g (x+ε) := by
  let Y : SpectrallyNegativeLevy P 𝓕.rightCont := {
    X with
    adapted := fun t => (X.adapted t).mono (𝓕.le_rightCont t) le_rfl
    indepIncrements := fun s t hst=>levy_indepIncrements_rightCont X s t hst }
  letI := Y.isProbability
  let x' := x+ε
  have hxs : 0 < x' := by dsimp [x']; linarith
  have hlY : AdmissibleRate Y x δ l :=
    ⟨hl.1,hl.2.1,fun t=>(hl.2.2 t).mono (𝓕.le_rightCont t) le_rfl⟩
  have hlY' : AdmissibleRate Y x' δ l := hlY
  let U := KLP2012.riskProcess Y x' l
  let V := KLP2012.riskProcess Y x l
  have hTrans (s : ℝ≥0) (ω : Ω) : U s ω=V s ω+ε := by
    dsimp only [U,V,x',KLP2012.riskProcess]
    ring
  obtain ⟨hUa,hUm,hUR,hUL⟩ := KLP2012.Bridges.controlledRiskProcessCadlag Y x' δ l hlY'
  obtain ⟨hVa,hVm,hVR,hVL⟩ := KLP2012.Bridges.controlledRiskProcessCadlag Y x δ l hlY
  let τ := RefractedLevy2010.lower V 0
  have hτs : IsStoppingTime 𝓕.rightCont (fun ω=>(τ ω : WithTop ℝ≥0)) :=
    (KLP2012.Bridges.refractionRightContinuousPassage 𝓕.rightCont V hVa hVR 0).2
  let H (n : ℕ) : ℝ≥0 := (n+1:ℕ)
  let R (n : ℕ) : ℝ := max (x'+1) (H n)
  have hH (n : ℕ) : 0 < H n := by dsimp [H]; positivity
  have hR (n : ℕ) : 0 < R n := (by linarith : 0 < x'+1).trans_le (le_max_left _ _)
  let ρ (n : ℕ) := RefractedLevy2010.upper U (R n)
  have hρs (n : ℕ) : IsStoppingTime 𝓕.rightCont (fun ω=>(ρ n ω : WithTop ℝ≥0)) :=
    (KLP2012.Bridges.refractionRightContinuousPassage 𝓕.rightCont U hUa hUR (R n)).1
  let κ (n : ℕ) (ω : Ω) : ℝ≥0∞ := min (H n : ℝ≥0∞) (min (τ ω) (ρ n ω))
  let θ (n : ℕ) (ω : Ω) : ℝ≥0 := (κ n ω).toNNReal
  have hkH (n : ℕ) (ω : Ω) : κ n ω ≤ H n := min_le_left _ _
  have hkFin (n : ℕ) (ω : Ω) : κ n ω < ∞ := (hkH n ω).trans_lt ENNReal.coe_lt_top
  have hθEq (n : ℕ) (ω : Ω) : ((θ n ω : ℝ≥0):ℝ≥0∞)=κ n ω :=
    ENNReal.coe_toNNReal (hkFin n ω).ne
  have hθH (n : ℕ) (ω : Ω) : θ n ω ≤ H n :=
    ENNReal.coe_le_coe.mp (by rw [hθEq]; exact hkH n ω)
  have hAct (n : ℕ) (s : ℝ≥0) : MeasurableSet[𝓕.rightCont s] {ω|s < θ n ω} := by
    have hE : {ω : Ω|s < θ n ω} =
        {ω | s < H n} ∩ ({ω | (s : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0)} ∩
          {ω | (s : WithTop ℝ≥0) < (ρ n ω : WithTop ℝ≥0)}) := by
      ext ω
      simp only [mem_setOf_eq,mem_inter_iff]
      rw [←ENNReal.coe_lt_coe,hθEq]
      simp only [κ,lt_min_iff,ENNReal.coe_lt_coe]
      rfl
    rw [hE]
    exact (by simp : MeasurableSet[𝓕.rightCont s] {ω : Ω | s < H n}).inter
      ((hτs.measurableSet_gt s).inter ((hρs n).measurableSet_gt s))
  have hθm (n : ℕ) : Measurable (θ n) := by
    apply measurable_of_Ioi
    intro s
    exact 𝓕.rightCont.le s _ (hAct n s)
  have hτm : Measurable τ := by
    apply measurable_of_Ioi
    intro z
    by_cases h : z=⊤
    · simp [h]
    · lift z to ℝ≥0 using h with s hs
      exact 𝓕.rightCont.le s _ (hτs.measurableSet_gt s)
  have hBN (n : ℕ) (ω : Ω) (s : ℝ≥0) (hs : s < θ n ω) : U s ω ∈ Icc 0 (R n) := by
    have hsK : (s:ℝ≥0∞) < κ n ω := by rw [←hθEq]; exact ENNReal.coe_lt_coe.mpr hs
    have hτ : (s:ℝ≥0∞) < τ ω := hsK.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρ : (s:ℝ≥0∞) < ρ n ω := hsK.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    by_cases h0 : s=0
    · have e : U 0 ω=x' := by simp [U,KLP2012.riskProcess,Y,X.X_zero,KLP2012.cumulative]
      rw [h0,e]
      exact ⟨hxs.le, (by linarith : x'≤x'+1).trans (le_max_left _ _)⟩
    · have hs0 := pos_of_ne_zero h0
      have hv : 0 ≤ V s ω := by
        by_contra! H'
        exact hτ.not_ge ((iInf_le _ s).trans (iInf_le _ ⟨hs0,H'⟩))
      have hu : U s ω ≤ R n := by
        by_contra! H'
        exact hρ.not_ge ((iInf_le _ s).trans (iInf_le _ ⟨hs0,H'⟩))
      exact ⟨by rw [hTrans]; linarith,hu⟩
  let rate (t : ℝ) (ω : Ω) := l t.toNNReal ω
  have hrM : Measurable (Function.uncurry rate) :=
    hl.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hP (n : ℕ) : Integrable (fun ω=>∫ t in (0:ℝ)..(θ n ω:ℝ),
      Real.exp (-q*t)*rate t ω) P := by
    let w (p : Ω×ℝ) := if 0 ≤ p.2 ∧ p.2 < (θ n p.1:ℝ) then Real.exp (-q*p.2)*rate p.2 p.1 else 0
    have hm : Measurable w := by
      apply Measurable.ite
      · exact (measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp ((hθm n).comp measurable_fst)))
      · exact ((measurable_const.mul measurable_snd).exp).mul (hrM.comp measurable_swap)
      · exact measurable_const
    let d (t : ℝ) := (Ici 0).indicator (fun t=>Real.exp (-q*t)*δ) t
    have hdi : Integrable d volume := by
      apply (integrable_indicator_iff measurableSet_Ici).2
      rw [IntegrableOn,←restrict_Ioi_eq_restrict_Ici]
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mul_const δ
    have hB : Integrable w (P.prod volume) := by
      have H' : Integrable (fun p : Ω×ℝ=>d p.2) (P.prod volume) := by
        simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=P)).mul_prod hdi
      apply H'.mono' hm.aestronglyMeasurable
      filter_upwards [] with p
      dsimp only [w,d]
      by_cases hh : 0 ≤ p.2
      · rw [indicator_of_mem (mem_Ici.mpr hh)]
        split_ifs
        · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hl.2.1 _ _).1)]
          exact mul_le_mul_of_nonneg_left (hl.2.1 _ _).2 (Real.exp_nonneg _)
        · exact by simpa only [norm_zero] using mul_nonneg (Real.exp_nonneg (-q*p.2)) hδ
      · rw [indicator_of_notMem (show p.2∉Ici (0:ℝ) from hh),if_neg (fun h=>hh h.1),norm_zero]
    have e (ω : Ω) : (∫ t,w (ω,t))=∫ t in (0:ℝ)..(θ n ω:ℝ),Real.exp (-q*t)*rate t ω := by
      have he := intervalIntegral.integral_of_le (f:=fun t : ℝ=>Real.exp (-q*t)*rate t ω) (μ:=volume) (show 0 ≤ (θ n ω:ℝ) from (θ n ω).2)
      rw [he,integral_Ioc_eq_integral_Ioo,←integral_Ico_eq_integral_Ioo,
        ←integral_indicator measurableSet_Ico]
      apply integral_congr_ae
      exact ae_of_all _ (fun t=>by rw [indicator_apply]; rfl)
    simpa only [e] using hB.integral_prod_left
  have hBudget (n : ℕ) : (∫ ω,∫ t in (0:ℝ)..(θ n ω:ℝ),Real.exp (-q*t)*rate t ω ∂volume ∂P) ≤ g x' := by
    obtain ⟨f,hf,hcf,hfZ,hfn,he,hHf⟩ := KLP2012.Bridges.compactRateHJBProfile Y q δ (R n) a M ha (hR n) g hg hg0 hM
      (fun y hy r hr=>hHJB y hy r hr)
    have hBF (y : ℝ) : ‖f y‖≤M := by rw [Real.norm_eq_abs,abs_of_nonneg (hfn y).1]; exact (hfn y).2
    have H' := KLP2012.Bridges.localSmoothRateBudget Y x' δ q hδ hq.le l hlY' U rfl hUm (H n) (hH n)
      (θ n) (hθm n) (hθH n) (hAct n) (R n) a M (hR n).le ha (hBN n) f hf hcf (fun y=>(hfn y).1) hBF hfZ (fun y hy r hr=>by linarith [hHf y hy r hr]) (hP n)
    rw [he x' (by dsimp [R]; linarith [le_max_left (x'+1) (H n)])] at H'
    exact H'
  have hCov (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (hτt : ENNReal.ofReal t < τ ω) :
      ∀ᶠ n in atTop,ENNReal.ofReal t < κ n ω := by
    let t' : ℝ≥0 := t.toNNReal+1
    obtain ⟨B,hB⟩ := KLP2012.Bridges.cadlagCompactUpperBound (U · ω) (hUR ω) (hUL ω) t'
    obtain ⟨n,hn⟩ := exists_nat_gt (max (t+1) B)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
    have hHt : t < (H m:ℝ) := by dsimp [H]; push_cast; linarith [le_max_left (t+1) B]
    have hHr : B ≤ R m := by
      have hp : B ≤ (H m:ℝ) := by dsimp [H]; push_cast; linarith [le_max_right (t+1) B]
      exact hp.trans (le_max_right _ _)
    have hB' : (t':ℝ≥0∞) ≤ ρ m ω := by
      unfold ρ RefractedLevy2010.upper
      apply le_iInf
      intro s
      apply le_iInf
      intro hs
      apply ENNReal.coe_le_coe.mpr
      by_contra! H'
      exact hs.2.not_ge ((hB s H'.le).trans hHr)
    have hlt : ENNReal.ofReal t < (t':ℝ≥0∞) := by
      apply (ENNReal.ofReal_lt_coe_iff ht).mpr
      change t < ((t.toNNReal+1 : ℝ≥0):ℝ)
      rw [NNReal.coe_add,NNReal.coe_one,Real.coe_toNNReal _ ht]
      linarith
    exact lt_min ((ENNReal.ofReal_lt_coe_iff ht).mpr hHt) (lt_min hτt (hlt.trans_le hB'))
  have hK (n : ℕ) : Measurable (κ n) := by
    have hE : κ n=fun ω=>(θ n ω:ℝ≥0∞) := funext (fun ω=>(hθEq n ω).symm)
    rw [hE]
    exact ENNReal.continuous_coe.measurable.comp (hθm n)
  have hE (n : ℕ) (ω : Ω) :
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < κ n ω}=Ico 0 (θ n ω:ℝ) := by
    ext t
    rw [←hθEq]
    constructor
    · rintro ⟨ht,hh⟩
      exact ⟨ht,(ENNReal.ofReal_lt_coe_iff ht).mp hh⟩
    · rintro ⟨ht,hh⟩
      exact ⟨ht,(ENNReal.ofReal_lt_coe_iff ht).mpr hh⟩
  have fin := KLP2012.Bridges.cashLimitFromClockExhaustion P δ q hδ hq rate hrM
    (fun t ω=>hl.2.1 _ _) τ hτm κ hK
    (fun n ω=>(min_le_right _ _).trans (min_le_left _ _)) hCov (g x') (fun n=>by
      simp_rw [hE n,integral_Ico_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo]
      have hh := hBudget n
      simp_rw [intervalIntegral.integral_of_le (f:=fun t : ℝ=>Real.exp (-q*t)*rate t _) (μ:=volume) (show 0 ≤ (θ n _:ℝ) from (θ n _).2)] at hh
      exact hh)
  exact fin
