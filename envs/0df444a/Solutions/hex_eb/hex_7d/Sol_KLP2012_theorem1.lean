-- Prove2me | solution 1 for KLP2012.theorem1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:21:55.81122+00:00
-- url     : https://prove2.me/submissions/92af53a5-cdd9-4443-b45a-11e75d1fb920
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c1.hex_97.Thm_KLP2012_lemma4
import Theorems.hex_39.hex_28.Thm_KLP2012_lemma5
import Theorems.hex_6b.hex_0f.Thm_KLP2012_lemma6
import Theorems.hex_65.hex_06.Thm_KLP2012_lemma7
import Theorems.hex_dc.hex_47.Thm_KLP2012_Bridges_refractionValueContinuity
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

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
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U)
    (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (refractionRate b δ (U x)) = refractionValue Wtilde W q δ φ b x) :
    RefractionOptimal X q δ b U := by
  let v := refractionValue Wtilde W q δ φ b
  have hEq : bStar Wtilde W q δ φ=b := hb.csSup_eq
  have hS := KLP2012.lemma5 X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha
    (hEq.symm ▸ hb)
  rw [hEq] at hS
  have hD := KLP2012.lemma7 X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha b hb
  have hHJB := (KLP2012.lemma6 X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha b hb).2.mpr hD
  have hC := KLP2012.Bridges.refractionValueContinuity X hX q δ φ b hq.le hb.1.1 W Wtilde hW hWtilde
  have hC0 := hC 0 (mem_Ici.mpr le_rfl)
  have hAd : AdmissibleRateFamily X δ (refractionFamilyRate δ b U) := fun x hx=>(hU x hx).2
  exact ⟨hU,fun x hx=>(hvalue x hx).trans
    (KLP2012.lemma4 X hX δ hδ q hq _ hAd v hvalue hS hC0 hHJB x hx)⟩
