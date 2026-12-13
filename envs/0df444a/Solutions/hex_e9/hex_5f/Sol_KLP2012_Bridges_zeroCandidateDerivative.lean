-- Prove2me | solution 1 for KLP2012.Bridges.zeroCandidateDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:06:26.137355+00:00
-- url     : https://prove2.me/submissions/fddca4ba-2644-4f12-b62f-1b172a4c518a

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_ae.hex_29.Thm_KLP2012_lemma1
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
import Theorems.hex_32.hex_1b.Thm_KLP2012_Bridges_zeroThresholdSlopeMixture
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open Kyprianou.Ch08
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (hb : IsGreatest (bMinimizers Wtilde W q δ φ) 0) :
    ∀ x>0,deriv (refractionValue Wtilde W q δ φ 0) x≤1 := by
  let V := Wtilde
  obtain ⟨_,hDom,hOrd⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hB := hb.csSup_eq
  have hpP : Phi X.ψ q=p := hp.csSup_eq
  have hφP : Phi (fun θ=>X.ψ θ-δ*θ) q=φ := hφ.csSup_eq
  have hOrd' := hOrd hq
  rw [hpP,hφP] at hOrd'
  have hr0 := hOrd'.1.trans hOrd'.2
  obtain ⟨Y,hPath,hσY,hνY,hψY,hdY⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  have hVB : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσY,hνY]
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hWtilde.1,hWtilde.2.1,hWtilde.2.2.1,hWtilde.2.2.2.1,?_⟩
    intro θ hθ hQ
    simpa only [hψY,neg_mul] using hWtilde.2.2.2.2 θ hθ (by simpa only [hψY] using hQ)
  obtain ⟨f,hf,hcmF⟩ := hcm
  have hYC : CompletelyMonotoneDensity Y := ⟨f,⟨hf.1,hf.2.1,hνY.trans hf.2.2⟩,hcmF⟩
  have hYN : ¬ Y.HasMonotonePaths := by
    rintro ⟨hBY,hn|hn⟩
    · rw [hdY] at hn
      linarith [hδ.2 (hVB.mp hBY)]
    · exact hX.1 ⟨hVB.mp hBY,Or.inr (hνY.symm.trans hn)⟩
  haveI := X.isProbability
  have hYS : Y.Standing := by
    refine ⟨hYN, ?_, Or.inr (Or.inr ?_)⟩
    · rw [show Y.X 1 = (fun ω => X.X 1 ω-δ*(1:ℝ≥0)) from funext (hPath 1)]
      exact hX.2.1.sub (integrable_const _)
    · rw [hνY,hf.2.2]
      exact withDensity_absolutelyContinuous _ _
  have hrY : Noba2018.Periodic.phi Y q=φ := by
    unfold Noba2018.Periodic.phi
    simp_rw [hψY]
    exact hφ.csSup_eq
  have hrE : Y.ψ φ=q := by rw [hψY];exact hφ.1.2
  have hTail (θ : ℝ) (ht : φ<θ) : q<Y.ψ θ := by
    rw [hψY]
    exact (hDom.2 θ (hr0.trans ht).le).1 (hφP.symm ▸ ht)
  obtain ⟨_,μ,hμ,_,_⟩ := Noba2018.Periodic.cmScaleMixture Y q hq V hVY hYC
    (hrY.symm ▸ hr0) (hrY.symm ▸ hrE) (hrY.symm ▸ hTail)
  letI : IsFiniteMeasure μ := hμ.1
  have hExp (x : ℝ) (hx:0<x) : V x=(deriv Y.ψ φ)⁻¹*Real.exp (φ*x)-
      (∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ) := by
    have e := hμ.2.2 x hx
    rw [hrY,div_eq_mul_inv,mul_comm (Real.exp (φ*x))] at e
    exact e
  have J := KLP2012.Bridges.zeroThresholdSlopeMixture V μ hWtilde.1 hWtilde.2.1
    hWtilde.2.2.1 hWtilde.2.2.2.1 (deriv Y.ψ φ)⁻¹ φ δ hr0 hδ.1.le hExp
  let v := refractionValue V W q δ φ 0
  have vE := KLP2012.Bridges.zeroThresholdValueGlobal X δ q p φ hδ hq W V hW hWtilde hp hφ
  have hMono : AntitoneOn (deriv v) (Ioi 0) := by
    simpa only [v,vE] using J.1
  have hdv (x : ℝ) (hx : 0<x) : deriv v x=(δ/φ)*deriv V x-δ*V x := by
    simpa only [v,vE] using J.2 x hx
  have hTh := (KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW V hWtilde
    p φ hp hφ ⟨f,hf,hcmF⟩ a ha).2.2.2.2.2.2.2
  have hz : bStar V W q δ φ=0 := hB
  have hn := mt hTh.mpr (show ¬0<bStar V W q δ φ by simp [hz])
  have H := KLP2012.lemma1 Y hYS q hq.le V hVY
  have hc (d w : ℝ)
      (hD : Tendsto (deriv V) (𝓝[>] (0:ℝ)) (𝓝 d))
      (hW : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 w)) :
      ∀ x>0,deriv v x≤(δ/φ)*d-δ*w := by
    have h := ((hD.const_mul (δ/φ)).sub (hW.const_mul δ)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hdv y hy).symm)
    intro x hx
    haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hyx
    exact hMono hy hx (mem_Iio.mp hyx).le
  intro x hx
  change deriv v x≤1
  by_cases hGaussian : 0<X.σ
  · have hσ : 0<Y.σ := hσY.symm ▸ hGaussian
    have hBY : ¬ Y.BoundedVariation := fun hh=>hσ.ne' hh.1
    have hw : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [if_neg hBY] using H.1
    have hd : Tendsto (deriv V) (𝓝[>] (0:ℝ)) (𝓝 (2/X.σ^2)) := by simpa only [hσY] using H.2.1 hσ
    have hφb : 2*δ/X.σ^2 ≤ φ := le_of_not_gt (fun hh=>hn (Or.inl ⟨hGaussian,hh⟩))
    apply (hc _ _ hd hw x hx).trans
    rw [mul_zero,sub_zero]
    calc (δ/φ)*(2/X.σ^2) = (2*δ/X.σ^2)/φ := by ring
      _ ≤ 1 := (div_le_iff₀ hr0).2 (by simpa using hφb)
  · have hσ : X.σ=0 := le_antisymm (le_of_not_gt hGaussian) X.σ_nonneg
    have hσ' : Y.σ=0 := hσY.trans hσ
    have hFinite : X.ν (Iio (0:ℝ))<⊤ := lt_top_iff_ne_top.mpr (fun hh=>hn (Or.inr (Or.inr ⟨hσ,hh⟩)))
    have hFinite' : Y.ν (Iio (0:ℝ))<⊤ := by simpa only [hνY]
    have hBY := Noba2018.Periodic.Bridges.finiteNegativeActivityBV Y hσ' hFinite'
    have hD0 : 0<X.drift-δ := sub_pos.mpr (hδ.2 (hVB.mp hBY))
    have hDX : 0<X.drift := hδ.1.trans (hδ.2 (hVB.mp hBY))
    let M := (X.ν (Iio (0:ℝ))).toReal+q
    have hw : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 ((X.drift-δ)⁻¹)) := by simpa only [if_pos hBY,hdY] using H.1
    have hD : Tendsto (deriv V) (𝓝[>] (0:ℝ)) (𝓝 (M/(X.drift-δ)^2)) := by
      simpa only [M,hdY,hνY] using H.2.2.1 hσ' hFinite'
    have hPhi : δ*M/(X.drift*(X.drift-δ))≤φ :=
      le_of_not_gt (fun hh => hn (Or.inr (Or.inl ⟨hσ,hFinite,hh⟩)))
    have hCross := (div_le_iff₀ (mul_pos hDX hD0)).mp hPhi
    apply (hc _ _ hD hw x hx).trans
    have den : 0<φ*(X.drift-δ)^2 := mul_pos hr0 (pow_pos hD0 2)
    -- Multiplying the claimed bound by the positive denominator reduces it to hCross.
    have hh : δ/φ*(M/(X.drift-δ)^2)-δ*(X.drift-δ)⁻¹ =
        (δ*M-δ*φ*(X.drift-δ))/(φ*(X.drift-δ)^2) := by
      field_simp [hr0.ne',hD0.ne'] <;> ring
    rw [hh]
    apply (div_le_iff₀ den).2
    nlinarith [hCross]
