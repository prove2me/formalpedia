-- Prove2me | solution 1 for Mata2024.Bridges.actualFirstMarkCoreEquation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:53.519396+00:00
-- url     : https://prove2.me/submissions/c0b10751-7ee0-4ad4-adca-a3d30119c77c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_c4.hex_0d.Thm_Mata2024_Bridges_actualUpperFirstMarkRawRepresentation
import Theorems.hex_fe.hex_65.Thm_Mata2024_Bridges_signedCoreAndMarkPaths
import Theorems.hex_4b.hex_29.Thm_Mata2024_Bridges_signedDriverIntegralTransfer
import Theorems.hex_0c.hex_10.Thm_Mata2024_Bridges_rawUpperMarkKernelPathwise
import Theorems.hex_f6.hex_8b.Thm_Mata2024_Bridges_rawUpperStateClockJoint
import Theorems.hex_a1.hex_a9.Thm_Mata2024_Bridges_jointMarkIntegralTransfer
import Theorems.hex_eb.hex_4f.Thm_Mata2024_Bridges_firstMarkEffectiveReward
import Theorems.hex_33.hex_14.Thm_Mata2024_Bridges_rawUpperKilledOccupationJoint
import Theorems.hex_dd.hex_b1.Thm_Mata2024_Bridges_hresMeasurableAndBounded
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution {Ω Λ Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Q : Measure Λ) (R : Measure Ξ) (μ : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure μ]
    (e r : ℝ) (he : e*e=1) (hr : 0 < r)
    (Y : Λ→ℝ≥0→ℝ) (J : Ξ→ℝ≥0→ℝ) (T A : Ξ→ℝ)
    (hYm : Measurable Y) (hJm : Measurable J)
    (hLaw : P.map (fun ω t => e*M.X t ω)=(Q.prod R).map (fun (p : Λ×Ξ) t => Y p.1 t+J p.2 t))
    (hT : AEMeasurable T R) (hA : AEMeasurable A R)
    (hM : R.map (fun w => (T w,A w))=(expMeasure r).prod μ)
    (hCore : ∀ᵐ w ∂Q, IsCadlag (Y w) ∧ Y w 0=0)
    (hMark : ∀ᵐ p ∂Q.prod R, let s := (T p.2).toNNReal
      IsCadlag (Y p.1) ∧ IsCadlag (fun t => Y p.1 t+J p.2 t) ∧
      Y p.1 0+J p.2 0=0 ∧ Y p.1 0=0 ∧ 0 < T p.2 ∧ A p.2=J p.2 s ∧ 0 < A p.2 ∧
      (∀ t < s,J p.2 t=0) ∧ (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y p.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y p.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y p.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y p.1 s)))
    (q b C : ℝ) (hq : 0 < q) (hb : 0 < b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y,‖f y‖≤C) :
    let H := Hres M q b f
    let g (y : ℝ) := f y+r*(∫ z,H (min b (y+e*z)) ∂μ)
    Measurable g ∧ (∀ y,‖g y‖≤C+r*(C/q)) ∧
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let U (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let D : ℝ≥0∞ := strictBelow U 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < D then Real.exp (-(q+r)*t)*g (U t.toNNReal ()) else 0) ∧
      ∀ x∈Icc 0 b,H x=∫ w,G (x,fun t => e*Y w t) ∂Q := by
  dsimp only
  let H := Hres M q b f
  let k (y : ℝ) := ∫ z,H (min b (y+e*z)) ∂μ
  let g (y : ℝ) := f y+r*k y
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have B := Mata2024.Bridges.hresMeasurableAndBounded M q b C hq hb.le hC f hf (fun z _ => hB z)
  have hc : 0≤C/q := div_nonneg hC hq.le
  have hK : Measurable (fun p : ℝ×ℝ => H (min b (p.1+e*p.2))) :=
    B.1.comp (measurable_const.min (measurable_fst.add (measurable_snd.const_mul e)))
  have hkm : Measurable k := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable g := hf.add (hkm.const_mul r)
  have hGbound (y : ℝ) : ‖g y‖≤C+r*(C/q) := by
    have Hk : ‖k y‖≤C/q := by
      simpa only [probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ)
          (f := fun z => H (min b (y+e*z))) (Eventually.of_forall fun z => B.2.1 _))
    exact (norm_add_le _ _).trans (add_le_add (hB y)
      (by rw [norm_mul,Real.norm_eq_abs,abs_of_pos hr]; exact mul_le_mul_of_nonneg_left Hk hr.le))
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawUpperKilledOccupationJoint (q+r) b hb.le g hg
  refine ⟨hg,hGbound,G,hmG,hG,?_⟩
  intro x hx
  obtain ⟨B0,H0,_,hmH0,hH0,hB0,hPath⟩ :=
    Mata2024.Bridges.actualUpperFirstMarkRawRepresentation M b x q e C hb.le hq hx hC f hf hB
  have hX : Measurable (fun ω t => M.X t ω) :=
    measurable_pi_lambda _ fun t => (M.adapted t).mono (F.le t) le_rfl
  have E := Mata2024.Bridges.signedDriverIntegralTransfer P Q R _ Y J hX hYm hJm e he hLaw H0 hmH0
  obtain ⟨Z,S,hmZ,hmS,hS⟩ := Mata2024.Bridges.rawUpperStateClockJoint b hb.le
  let U (w : Λ) (t : ℝ≥0) := e*Y w t
  let V (p : Λ×Ξ) (t : ℝ≥0) := e*(Y p.1 t+J p.2 t)
  have hU : Measurable U := measurable_pi_lambda _ fun t => ((measurable_pi_apply t).comp hYm).const_mul e
  let C0 (w : Λ) := S (x,U w)
  let Z0 (p : Λ×ℝ≥0) := Z ((x,U p.1),p.2)
  have hC0 : Measurable C0 := hmS.comp (measurable_const.prodMk hU)
  have hZ0 : Measurable Z0 := hmZ.comp ((measurable_const.prodMk (hU.comp measurable_fst)).prodMk measurable_snd)
  let K (p : Λ×(ℝ×ℝ)) :=
    (∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < min (C0 p.1) p.2.1.toNNReal then
      Real.exp (-q*t)*f (Z0 (p.1,t.toNNReal)) else 0)+
      (if (p.2.1.toNNReal:ℝ≥0∞) ≤ C0 p.1 then
        Real.exp (-q*p.2.1)*H (min b (Z0 (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0)
  have HK := Mata2024.Bridges.firstMarkEffectiveReward Q μ q r b e C (C/q) hq hr hC hc
    Z0 hZ0 C0 hC0 f H hf B.1 hB B.2.1
  have Hrel : ∀ᵐ p ∂Q.prod R,H0 (V p)=K (p.1,T p.2,A p.2) := by
    filter_upwards [hMark] with p ha
    rcases ha with ⟨hy,hv,h0,h0y,ht,ha,ha',hBefore,hNo,hAt⟩
    let s := (T p.2).toNNReal
    have hs : 0 < s := Real.toNNReal_pos.mpr ht
    obtain ⟨hu,hv',hv'',hL,hB',hJ',hClock⟩ :=
      Mata2024.Bridges.signedCoreAndMarkPaths (Y p.1) (J p.2) s hs hy hv hBefore
        (ha ▸ ha') hNo hAt e he
    have v0 : V p 0=0 := by simp [V,h0]
    have u0 : U p.1 0=0 := by simp [U,h0y]
    have HB0 : B0 (V p)=(s:WithTop ℝ≥0) := (hB0 (V p) hv'' v0).trans hClock
    obtain ⟨hz,hT0⟩ := hS x (U p.1) hu u0
    have hh := hPath (V p) hv' v0
    dsimp only at hh
    rw [hh,HB0,WithTop.untopD_coe]
    have hh' := Mata2024.Bridges.rawUpperMarkKernelPathwise
      (U p.1) (V p) hu hv' s hs hL hB' b x (e*A p.2) q (by rwa [ha]) f H
    dsimp only at hh'
    convert hh' using 1
    · rfl
    · unfold K C0 Z0
      simp only [hz,hT0]
      rw [← show (s:ℝ)=T p.2 by exact Real.coe_toNNReal _ ht.le]
      simp only [Real.toNNReal_coe]
      have hDisc : Mata2024.disc q (s:WithTop ℝ≥0)=Real.exp (-q*(s:ℝ)) := rfl
      rw [hDisc]
      simp only [ite_mul,zero_mul]
      congr 1
      exact agreeIte Iff.rfl _ _
  rw [hH0,E,integral_congr_ae Hrel,
    Mata2024.Bridges.jointMarkIntegralTransfer Q R ((expMeasure r).prod μ) _ (hT.prodMk hA) hM K HK.1,
    HK.2.2.2]
  apply integral_congr_ae
  filter_upwards [hCore] with w ⟨hw,h0⟩
  have hu : IsCadlag (U w) := by
    intro t
    obtain ⟨h, l, ht⟩ := hw t
    exact ⟨continuousWithinAt_const.mul h,e*l,tendsto_const_nhds.mul ht⟩
  have u0 : U w 0=0 := by simp [U,h0]
  have gg := hG x (U w) hu u0
  obtain ⟨hz,hs⟩ := hS x (U w) hu u0
  dsimp only at gg hz hs
  rw [gg]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  change (if (t.toNNReal:ℝ≥0∞) < S (x,U w) then
    Real.exp (-(q+r)*t)*g (Z ((x,U w),t.toNNReal)) else 0)=_
  rw [hz,hs]
