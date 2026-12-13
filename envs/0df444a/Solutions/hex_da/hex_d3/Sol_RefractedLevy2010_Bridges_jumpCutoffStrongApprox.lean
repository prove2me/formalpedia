-- Prove2me | solution 1 for RefractedLevy2010.Bridges.jumpCutoffStrongApprox
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:03.924941+00:00
-- url     : https://prove2.me/submissions/c8ade5f0-4d54-4a3f-be7e-a8b9a5cf2529

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_92.hex_7b.Thm_RefractedLevy2010_Bridges_finiteNegativePRMProcess
import Theorems.hex_8e.hex_a1.Thm_RefractedLevy2010_Bridges_actualSmallJumpCompactCouplingExact
import Theorems.hex_35.hex_8e.Thm_RefractedLevy2010_Bridges_negativeCutoffSplitPath
import Theorems.hex_fe.hex_6a.Thm_RefractedLevy2010_Bridges_levyAffineTransform
import Theorems.hex_7c.hex_60.Thm_RefractedLevy2010_Bridges_truncatedJumpExponentDrift

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (c : ℝ) :
    let r (n : ℕ) := ((n:ℝ)+1)⁻¹
    let S (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | r n ≤ |z|}
    let d (n : ℕ) := c-∫ y in S n,y ∂ν
    ∃ (ι : ℕ → ℕ) (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ),
      StrictMono ι ∧
      (∀ n,IsLevyProcess (F n) P) ∧
      (∀ n t,Measurable (F n t)) ∧
      (∀ t,Measurable (G t)) ∧ G 0=(fun _ => 0) ∧
      (∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-d (ι n)*(t:ℝ))) ∧
      (∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T)) ∧
      ∀ n t θ,0≤θ → Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
        (∫ ω,Real.exp (θ*F n t ω) ∂P)
        =Real.exp ((t:ℝ)*laplaceExponent c 0 (ν.restrict (Iic (-r (ι n)))) θ) := by
  classical
  intro r S d
  let B₀ := Iic (-1:ℝ)
  let B (n : ℕ) := Iic (-r n)
  let Raw (b : Set ℝ) (t : ℝ≥0) (ω : Ω) :=
    -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ b, ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hFin (a : ℝ) (ha : 0<a) : ν (Iic (-a))<⊤ := by
    apply lt_of_le_of_lt (measure_mono (show Iic (-a) ⊆ {x : ℝ | a ≤ |x|} from fun x hx => ?_))
      (hν.measure_setOf_abs_ge_lt_top ha)
    have h : x ≤ -a := hx
    rw [mem_setOf_eq,abs_of_neg (h.trans_lt (neg_neg_of_pos ha))]
    linarith
  have H0 : ∀ t,Measurable (Raw B₀ t) :=
    (Bridges.finiteNegativePRMProcess P ν K J hd B₀ measurableSet_Iic
      (Iic_subset_Iic.mpr (by norm_num)) (hFin 1 one_pos)).2.1
  have H (n : ℕ) := Bridges.finiteNegativePRMProcess P ν K J hd (B n) measurableSet_Iic
    (Iic_subset_Iic.mpr (neg_nonpos.mpr (hr n).le)) (hFin (r n) (hr n))
  obtain ⟨M,ι,L,hι,hMm,hLm,_,hM,hU⟩ := Bridges.actualSmallJumpCompactCouplingExact P ν hν K J hd
  let F (n : ℕ) (t : ℝ≥0) (ω : Ω) := Raw (B (ι n)) t ω + d (ι n)*(t:ℝ)
  let G₀ (t : ℝ≥0) (ω : Ω) := Raw B₀ t ω+L t ω+c*(t:ℝ)
  let G (t : ℝ≥0) (ω : Ω) := if t=0 then 0 else G₀ t ω
  have hF (n : ℕ) : IsLevyProcess (F n) P := by
    have HH : IsLevyProcess (Raw (B (ι n))) P := (H (ι n)).1
    simpa only [one_mul] using Bridges.levyAffineTransform P (Raw (B (ι n))) HH 1 (d (ι n))
  have hFm (n : ℕ) (t : ℝ≥0) : Measurable (F n t) := ((H (ι n)).2.1 t).add_const _
  have hGm (t : ℝ≥0) : Measurable (G t) := by
    by_cases h : t=0
    · simpa [G,h] using (measurable_const : Measurable (fun _ : Ω => (0:ℝ)))
    · simp only [G,if_neg h,G₀]; exact ((H0 t).add (hLm t)).add_const _
  have hFanti : ∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-d (ι n)*(t:ℝ)) := by
    have h0 : ∀ᵐ ω ∂P,∀ n,Monotone (fun t => -Raw (B (ι n)) t ω) :=
      ae_all_iff.mpr fun n => (H (ι n)).2.2.1
    filter_upwards [h0] with ω hh n s t hst
    dsimp only [F]
    linarith [hh n hst]
  have hSplit := Bridges.negativeCutoffSplitPath P ν hν K J hd
  have hG₀ : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G₀ t ω) atTop (Iic T) := by
    filter_upwards [hSplit,hU] with ω hs hu T
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu T) e he] with n hn t ht
    have hFpath : F n t ω = Raw B₀ t ω + M (ι n) t ω + c*(t:ℝ) := by
      dsimp only [F]
      rw [show Raw (B (ι n)) t ω=Raw B₀ t ω+Raw (S (ι n)) t ω from hs (ι n) t,
        show M (ι n) t ω=Raw (S (ι n)) t ω-(t:ℝ)*(∫ y in S (ι n),y ∂ν) from hM (ι n) t ω]
      dsimp only [d]
      ring
    have h := hn t ht
    rw [Real.dist_eq] at h ⊢
    rw [hFpath]
    convert h using 2
    dsimp [G₀]
    ring
  have hGconv : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T) := by
    filter_upwards [hG₀] with ω hw
    have hz : G₀ 0 ω=0 := by
      have H := (hw 0).tendsto_at (show (0:ℝ≥0)∈Iic 0 from mem_Iic.mpr le_rfl)
      have e : (fun n => F n 0 ω)=fun _ => 0 := funext fun n => congrFun (hF n).start_zero ω
      rw [e] at H
      exact tendsto_nhds_unique H tendsto_const_nhds
    have he : (fun t => G t ω) = fun t => G₀ t ω := by
      funext t
      by_cases ht : t=0
      · subst t; simp [G,hz]
      · simp [G,ht]
    rw [he]
    exact hw
  refine ⟨ι,F,G,hι,hF,hFm,hGm,by funext ω; simp [G],hFanti,hGconv,?_⟩
  intro n t θ hθ
  have hϕ (ω : Ω) : Real.exp (θ*F n t ω) =
      Real.exp (θ*(d (ι n)*(t:ℝ)))*Real.exp (θ*Raw (B (ι n)) t ω) := by
    rw [← Real.exp_add]; congr 1; dsimp [F]; ring
  have hRaw : Integrable (fun ω => Real.exp (θ*Raw (B (ι n)) t ω)) P := by
    apply (integrable_const (1:ℝ)).mono'
      (((H (ι n)).2.1 t).const_mul θ).exp.aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ (neg_nonpos.mpr ENNReal.toReal_nonneg))
  simp_rw [hϕ]
  refine ⟨hRaw.const_mul _,?_⟩
  rw [integral_const_mul,show (∫ ω,Real.exp (θ*Raw (B (ι n)) t ω) ∂P) =
      Real.exp ((t:ℝ)*∫ y in B (ι n), Real.exp (θ*y)-1 ∂ν) from (H (ι n)).2.2.2 t θ hθ,
      ← Real.exp_add,(Bridges.truncatedJumpExponentDrift ν hν c (r (ι n)) θ
        (hr _) (hr₁ _) hθ).2]
  congr 1
  dsimp only [d,S,B]
  ring
