-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translatedLowerAnalyticAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:23:26.717593+00:00
-- url     : https://prove2.me/submissions/00d5d0e9-2a35-4e3d-954a-fb4b584384f5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_55.hex_82.Thm_RefractedLevy2010_Bridges_translatedTiltQuotient
import Theorems.hex_8f.hex_7b.Thm_RefractedLevy2010_Bridges_translatedScaleNumeratorLimit
import Theorems.hex_24.hex_eb.Thm_RefractedLevy2010_Bridges_translatedDerivativeTailLimit
import Theorems.hex_45.hex_45.Thm_RefractedLevy2010_Bridges_lowerTranslationDensityLimit

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hpos : ∀ n, 0 < an n)
    (hnb : ∀ n, 0 ≤ an n+b) :
    (∀ y, Tendsto (fun n => downDensity W V δ (b+an n) r (x+an n) (y+an n)) atTop
      (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      downDensity W V δ (b+an n) r (x+an n) (y+an n) ≤ C := by
  obtain ⟨hp0,hpr,hMW,_,hD0,_,C,D,hC,_,hLC,_⟩ :=
    Bridges.rootTiltScalesAndTails X δ 0 q hδ le_rfl hq W V hW hV p r hp hr
  have hr0 := hp0.trans hpr
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hXI : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYI : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hd.not_ge H.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hCmax (z : ℝ) : Real.exp (-p*z)*W z ≤ C :=
    ge_of_tendsto hLC ((eventually_ge_atTop z).mono fun a ha => hMW ha)
  have hWp (n : ℕ) : 0 < W (an n) :=
    Bridges.scalePositiveOnInterior X hXI q hq.le W hW _ (hpos n)
  obtain ⟨hPt,hU,hBound⟩ := Bridges.translatedTiltQuotient W p C hC hWmon hLC hMW hCmax an hAn hWp
  have hNum := Bridges.translatedScaleNumeratorLimit W V δ b x p an hWp hWmon
    (fun hx n => Bridges.scaleAbsolutelyContinuous X hXI q hq.le W hW _ _ (hnb n) (by linarith))
    hV.1 (fun hx => Bridges.scaleAbsolutelyContinuous Y hYI q hq.le V hVY 0 (x-b) le_rfl
      (sub_nonneg.mpr hx)) hPt (hU b x)
  have hRootDom := (Bridges.scalePairRootDomains X δ q hδ hq.le).1
  have he : Phi X.ψ q = p := hp.csSup_eq
  have hqr : q < X.ψ r := (hRootDom.2 r hr0.le).1 (he.symm ▸ hpr)
  have hWInt : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr0.le hqr).1
  have hDen := Bridges.translatedDerivativeTailLimit X hXI q p r b hq.le hp0 hpr W hW hWm hWn
    hWInt an hAn hWp hPt hBound
  exact Bridges.lowerTranslationDensityLimit W V δ b x p r hδ.1 hp0 hpr hWmon hWn hVn hV.1
    hD0 an hAn hWp hNum hDen
