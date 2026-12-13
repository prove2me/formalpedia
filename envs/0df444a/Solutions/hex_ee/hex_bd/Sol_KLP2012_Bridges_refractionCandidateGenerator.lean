-- Prove2me | solution 1 for KLP2012.Bridges.refractionCandidateGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:01:46.377648+00:00
-- url     : https://prove2.me/submissions/b19c7add-f2a6-4ce3-966b-62702f755419

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_39.hex_28.Thm_KLP2012_lemma5
import Theorems.hex_10.hex_45.Thm_KLP2012_Bridges_completeGeneratorDrivers
import Theorems.hex_0a.hex_87.Thm_KLP2012_Bridges_causalPrimitiveSignedGenerator
import Theorems.hex_cb.hex_74.Thm_KLP2012_Bridges_causalPrimitiveJets
import Theorems.hex_fd.hex_1e.Thm_KLP2012_Bridges_refractionValuePrimitiveProfile
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_b7.hex_2b.Thm_KLP2012_Bridges_generatorOnLeftAgreement
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
import Theorems.hex_89.hex_8b.Thm_KLP2012_Bridges_translateGenerator
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Kyprianou.Ch08
open scoped NNReal ENNReal Topology BigOperators _root_.Classical ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "DG" => Noba2018.Periodic.discountedGenerator
local notation "Pbar" => Noba2018.Periodic.Wbar

private theorem smoothJets (f : ℝ → ℝ) (c : ContDiffOn ℝ 2 f (Ioi 0)) :
    ∀ x>0,DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
  intro x hx
  have hc := c.deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
  exact ⟨(c.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx),
    (hc.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)⟩

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (V : ℝ → ℝ)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers V W q δ φ) b) :
  generatorIdentities X q δ b (refractionValue V W q δ φ b) := by
  classical
  let v := refractionValue V W q δ φ b
  let H := hFunction V W q δ φ b
  have hb0 : 0≤b := hb.1.1
  obtain ⟨Ω',m',Q,G,A,Y,hA,hY,hΨ,hΨY,hσ,hσY,hν,hνY,hc,hcY⟩ :=
    KLP2012.Bridges.completeGeneratorDrivers X hX δ hδ
  have hWA : IsScaleFunction A q W := by simpa only [IsScaleFunction,hΨ] using hW
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ hQ
    simpa only [hΨY,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hΨY] using hQ)
  have hGA (f : ℝ → ℝ) (x : ℝ) : DG A q f x=DG X q f x := by
    simp only [Noba2018.Periodic.discountedGenerator,SpectrallyNegativeLevy.generator,hσ,hc,hν]
  have hGY (f : ℝ → ℝ) (x : ℝ) : DG Y q f x=DG X q f x-δ*deriv f x := by
    simp only [Noba2018.Periodic.discountedGenerator,SpectrallyNegativeLevy.generator,hσY,hcY,hνY]
    ring
  obtain ⟨⟨F,hF,hEF⟩,hDW,hlog,_,_,_⟩ := KLP2012.lemma2 X hX q hq W hW hcm p hp
  have hWC : ContDiffOn ℝ ⊤ W (Ioi 0) := by
    have Hexp : ContDiff ℝ ⊤ (fun x : ℝ => (deriv X.ψ p)⁻¹ * Real.exp (p*x)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    exact (Hexp.contDiffOn.sub hF.1).congr (fun x hx=>hEF x hx)
  have hWC2 := hWC.of_le (by decide : (2:ℕ∞ω)≤⊤)
  have hWJ := smoothJets W hWC2
  have hconv : ConvexOn ℝ (Ioi 0) (deriv W) := by
    refine ⟨convex_Ioi _,?_⟩
    intro u hu w hw α β hα hβ hs
    have hz : α • u+β • w ∈ Ioi (0:ℝ) := (convex_Ioi (0:ℝ)) hu hw hα hβ hs
    calc deriv W (α • u+β • w) = Real.exp (Real.log (deriv W (α • u+β • w))) :=
            (Real.exp_log (hDW _ hz)).symm
      _ ≤ Real.exp (α • Real.log (deriv W u)+β • Real.log (deriv W w)) :=
        Real.exp_monotone (hlog.convexOn.2 hu hw hα hβ hs)
      _ ≤ α • Real.exp (Real.log (deriv W u))+β • Real.exp (Real.log (deriv W w)) :=
        convexOn_exp.2 (mem_univ _) (mem_univ _) hα hβ hs
      _ = _ := by rw [Real.exp_log (hDW u hu),Real.exp_log (hDW w hw)]
  have hρmon := hconv.monotoneOn_deriv (fun x hx=>(hWJ x hx).2)
  obtain ⟨_,hDom',hOrd⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hpP : Phi X.ψ q=p := hp.csSup_eq
  have hφP : Phi (fun θ=>X.ψ θ-δ*θ) q=φ := hφ.csSup_eq
  have hOrd' := hOrd hq
  rw [hpP,hφP] at hOrd'
  have hφ0 := hOrd'.1.trans hOrd'.2
  have hrY : Noba2018.Periodic.phi Y q=φ := by
    unfold Noba2018.Periodic.phi
    simp_rw [hΨY]
    exact hφ.csSup_eq
  obtain ⟨f,hf,hCM⟩ := hcm
  have hYC : CompletelyMonotoneDensity Y := ⟨f,⟨hf.1,hf.2.1,hνY.trans hf.2.2⟩,hCM⟩
  have hνA : A.ν ≪ volume := by rw [hν,hf.2.2]; exact withDensity_absolutelyContinuous _ _
  have hν0 : Y.ν ≪ volume := by rw [hνY,hf.2.2]; exact withDensity_absolutelyContinuous _ _
  have hrE : Y.ψ φ=q := by rw [hΨY];exact hφ.1.2
  have hTail (θ : ℝ) (ht : φ<θ) : q<Y.ψ θ := by
    rw [hΨY]
    exact (hDom'.2 θ (hφ0.trans ht).le).1 (hφP.symm ▸ ht)
  obtain ⟨_,μ,hμ,_,_⟩ := Noba2018.Periodic.cmScaleMixture Y q hq V hVY hYC
    (hrY.symm ▸ hφ0) (hrY.symm ▸ hrE) (hrY.symm ▸ hTail)
  letI : IsFiniteMeasure μ := hμ.1
  have hVC : ContDiffOn ℝ ⊤ V (Ioi 0) := by
    apply Noba2018.Periodic.laplaceMixtureAnalytic μ (deriv Y.ψ φ)⁻¹ φ V
    intro x hx
    have e := hμ.2.2 x hx
    rw [hrY,div_eq_mul_inv,mul_comm (Real.exp (φ*x))] at e
    exact e
  have hVC2 := hVC.of_le (by decide : (2:ℕ∞ω)≤⊤)
  have hVC1 := hVC.of_le (by decide : (1:ℕ∞ω)≤⊤)
  have hVJ := smoothJets V hVC2
  have hVharm := Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding Y hY q hq V hVY hν0 hVC2
  have hWharm := Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding A hA q hq W hWA hνA hWC2
  have hsmooth : SufficientlySmooth X v := by
    have hh := hb.csSup_eq
    simpa only [bStar,hh,v] using KLP2012.lemma5 X hX δ hδ q hq W hW V hV p φ hp hφ
      ⟨f,hf,hCM⟩ a ha (by simpa only [bStar,hh] using hb)
  have hQf : ContDiffOn ℝ 2 (fun z=> (1/H)*W z) (Ioi 0) :=
    (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ => 1/H) (Ioi 0)).mul hWC2
  have lin {L : SpectrallyNegativeLevy Q G} (x : ℝ) (hxf : 0<x)
      (α τ : ℝ) (f g : ℝ → ℝ)
      (hfI : L.GeneratorIntegrable f x) (hgI : L.GeneratorIntegrable g x)
      (jf : ∀ z>0,DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z)
      (jg : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ g z)
      (jgx : DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x) :
      DG L q (fun z=>α*f z+τ*g z) x=α*DG L q f x+τ*DG L q g x :=
    (Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets L q x α τ f g
      hfI hgI (jf x hxf).1 jgx.1 (Or.inr ⟨by
        filter_upwards [Ioi_mem_nhds hxf,jg] with y hy hy'
        exact ⟨(jf y hy).1,hy'⟩, (jf x hxf).2,jgx.2⟩)).2
  constructor
  · intro x hx hxb
    have hpj := smoothJets (fun z=>1/H*W z) hQf
    have hCon : EqOn v (fun z=>1/H*W z) (Iic x) := by
      intro z hz
      rw [show v z=refractionValue V W q δ φ b z from rfl,
        KLP2012.Bridges.valueBelowThreshold W V q δ φ b z hV.1 ((mem_Iic.mp hz).trans hxb)]
      ring
    have hDiff : DifferentiableOn ℝ v (Ioi 0) := by
      by_cases hv : X.BoundedVariation
      · exact (hsmooth.1 hv).differentiableOn one_ne_zero
      · exact (hsmooth.2 hv).differentiableOn (by decide)
    have hTwo : X.σ=0 ∨ (DifferentiableAt ℝ (deriv v) x ∧ DifferentiableAt ℝ (deriv (fun z=>1/H*W z)) x) := by
      by_cases hv : X.BoundedVariation
      · exact Or.inl hv.1
      · exact Or.inr ⟨(smoothJets v (hsmooth.2 hv) x hx).2,(hpj x hx).2⟩
    change DG X q v x = 0
    rw [KLP2012.Bridges.generatorOnLeftAgreement X q x hx v (fun z=>1/H*W z) hCon hDiff
      (fun z hz=>(hpj z hz).1.differentiableWithinAt) hTwo,←hGA]
    convert lin (L:=A) x hx (1/H) 0 W W (hWharm x hx).1 (hWharm x hx).1 hWJ
      (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hWJ y hy).1) (hWJ x hx) using 1
    · congr 2; funext t; ring
    · simp [(hWharm x hx).2]
  · intro x hx
    have hx0 := hb0.trans_lt hx
    change DG X q v x-δ*deriv v x+δ = 0
    rw [←hGY]
    rcases eq_or_lt_of_le hb0 with hbz|hbp
    · have ev : v = fun z=>(δ/φ)*V z+(-δ)*Pbar V z := by
        dsimp [v]
        rw [←hbz]
        exact KLP2012.Bridges.zeroThresholdValueGlobal X δ q p φ hδ hq W V hW hV hp hφ
      obtain ⟨hPC,hPD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV.1 hV.2.1
        hV.2.2.1 hV.2.2.2.1
      have hPC2 : ContDiffOn ℝ 2 (Pbar V) (Ioi 0) := by
        apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=1) isOpen_Ioi).2
        refine ⟨fun z hz=>(hPD z hz.ne').differentiableAt.differentiableWithinAt,by simp,?_⟩
        exact hVC1.congr (fun z hz=>(hPD z hz.ne').deriv)
      have hPV := (Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV.1 hV.2.1 hV.2.2.2.1).2.2.1
      have hPI := Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness Y (Pbar V)
        hPV hPC.continuousOn ⟨fun _=>hPC2.of_le (by decide),fun _=>hPC2⟩ x hx0
      have hPJ := smoothJets (Pbar V) hPC2
      rw [ev,lin x hx0 (δ/φ) (-δ) V (Pbar V) (hVharm x hx0).1 hPI hVJ
        (by filter_upwards [Ioi_mem_nhds hx0] with y hy; exact (hPJ y hy).1) (hPJ x hx0),
        (hVharm x hx0).2,
        Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding Y hY q hq V hVY hVC1 x hx0]
      ring
    · have HH := KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW V hV p φ hp hφ ⟨f,hf,hCM⟩ a ha
      have hdH := HH.2.2.2.2.2.2.1 b hbp
      have hLoc : IsLocalMin (hFunction V W q δ φ) b := by
        filter_upwards [Ioi_mem_nhds hbp] with t ht
        exact hb.1.2 t (mem_Ioi.mp ht).le
      have hFit : deriv W b=H := by
        have Hzero := hLoc.deriv_eq_zero
        rw [hdH] at Hzero
        have Z := (mul_eq_zero.mp Hzero).resolve_left hφ0.ne'
        linarith
      have hH : H≠0 := (hFit ▸ hDW b hbp).ne'
      let ρ (t : ℝ) := deriv (deriv W) (b+t)
      let D (t : ℝ) := deriv (deriv (deriv W)) (b+t)
      let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s,ρ u*Pbar V (s-u)
      let K (z : ℝ) := C (z-b)
      have hW' := hWC.deriv_of_isOpen (m:=3) isOpen_Ioi (by decide)
      have hW'' := hW'.deriv_of_isOpen (m:=2) isOpen_Ioi (by decide)
      have hW''' := hW''.deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
      have hpos (t : ℝ) (ht : 0≤t) : 0<b+t := by linarith
      have hρ (t : ℝ) (ht : 0≤t) : HasDerivAt ρ (D t) t := by
        have hD := ((hW''.differentiableOn (by decide) (b+t) (hpos t ht)).differentiableAt
          (Ioi_mem_nhds (hpos t ht))).hasDerivAt
        simpa only [ρ,D,Function.comp_def,id_eq,mul_one] using
          hD.comp t ((hasDerivAt_id t).const_add b)
      have hD : ContinuousOn D (Ici 0) :=
        hW'''.continuousOn.comp (continuous_const.add continuous_id).continuousOn (fun t ht=>hpos t ht)
      have hρM : Measurable ρ :=
        (measurable_deriv (deriv W)).comp (measurable_const.add measurable_id)
      let k := max 0 (-ρ 0)
      have hk : 0≤k := le_max_left _ _
      have hρk (t : ℝ) (ht : 0≤t) : 0≤ρ t+k := by
        have hm := hρmon hbp (hpos t ht) (by linarith : b≤b+t)
        have hk' := le_max_right (0:ℝ) (-ρ 0)
        dsimp [ρ,k] at hm hk' ⊢
        simp only [add_zero] at hk' ⊢
        linarith
      obtain ⟨hVm,_,_⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
      have hCJ := KLP2012.Bridges.causalPrimitiveJets V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hVm ρ D hρ hD
      have hKJ (z : ℝ) (hz : b<z) : DifferentiableAt ℝ K z ∧ DifferentiableAt ℝ (deriv K) z := by
        have h := hCJ (z-b) (sub_pos.mpr hz)
        refine ⟨h.1.comp z (differentiableAt_id.sub_const b),?_⟩
        have e : deriv K = fun y=>deriv C (y-b) := funext (fun _=>deriv_comp_sub_const _ _ _)
        rw [e]
        exact h.2.comp z (differentiableAt_id.sub_const b)
      have hCg := KLP2012.Bridges.causalPrimitiveSignedGenerator Y hY q hq V hVY hVC1 hVm ρ D hρM hρ hD
        k hk hρk (x-b) (sub_pos.mpr hx)
      have hTr := KLP2012.Bridges.translateGenerator Y q b (x-b) C
      have heq : b+(x-b)=x := by ring
      rw [heq] at hTr
      have hKg : DG Y q K x = deriv W x-H := by
        rw [hTr.2,hCg.2,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (sub_nonneg.mpr hx.le)]
        have hfc (t : ℝ) (ht : t ∈ Icc (0:ℝ) (x-b)) :
            HasDerivAt (fun u=>deriv W (b+u)) (ρ t) t := by
          simpa only [ρ,Function.comp_def,id_eq,mul_one] using
            (hWJ (b+t) (hpos t ht.1)).2.hasDerivAt.comp t ((hasDerivAt_id t).const_add b)
        have hhC : ContinuousOn ρ (Icc 0 (x-b)) :=
          fun t ht=>(hρ t ht.1).continuousAt.continuousWithinAt
        have hi : IntervalIntegrable ρ volume 0 (x-b) := hhC.intervalIntegrable_of_Icc (sub_nonneg.mpr hx.le)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le (sub_nonneg.mpr hx.le)] using hfc) hi,
          heq,add_zero,hFit]
      have eV : v = fun z=>(1/H)*W z+(δ/H)*K z :=
        funext (KLP2012.Bridges.refractionValuePrimitiveProfile W V q δ φ b hbp hV.1 hV.2.2.1
          (hW'.of_le (by decide)) hFit hH)
      have hWI : Y.GeneratorIntegrable W x := by
        unfold SpectrallyNegativeLevy.GeneratorIntegrable
        rw [hνY,←hν]
        exact (hWharm x hx0).1
      have hWY : DG Y q W x = -δ*deriv W x := by rw [hGY,←hGA,(hWharm x hx0).2]; ring
      rw [eV,lin x hx0 (1/H) (δ/H) W K hWI (hTr.1.mpr hCg.1) hWJ
        (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hKJ y hy).1) (hKJ x hx),hWY,hKg]
      field_simp
      ring
