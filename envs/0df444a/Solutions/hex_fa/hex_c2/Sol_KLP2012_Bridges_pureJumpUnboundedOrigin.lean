-- Prove2me | solution 1 for KLP2012.Bridges.pureJumpUnboundedOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:33.513427+00:00
-- url     : https://prove2.me/submissions/2081d3d7-4e78-4c1a-9adc-8f53d66d24c4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4f.hex_16.Thm_RefractedLevy2010_Bridges_classicalScaleRatioMonotone
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_fa.hex_33.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_unbounded_variation
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Theorems.hex_cf.hex_db.Thm_KLP2012_Bridges_concavityFromLogScaleRatios
import Theorems.hex_71.hex_92.Thm_KLP2012_Bridges_derivativeFromSubquadraticExponent
import Theorems.hex_b5.hex_50.Thm_KLP2012_Bridges_pureJumpSubquadraticExponent
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0≤q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hσ : X.σ=0) (hB : ¬X.BoundedVariation) :
    Tendsto (deriv W) (𝓝[>] (0:ℝ)) atTop := by
  let Y : SpectrallyNegativeLevy P 𝓕.rightCont := {
    X with
    adapted := fun s => (X.adapted s).mono (𝓕.le_rightCont s) le_rfl
    indepIncrements := fun s u h => levy_indepIncrements_rightCont X s u h }
  have hWY : IsScaleFunction Y q W := hW
  have hXY : ¬(Y.BoundedVariation ∧ Y.drift≤0) := fun h=>hB h.1
  have hd := scaleFunction_contDiff_one_of_unbounded_variation X q W hW hB
  have hDf (x : ℝ) (hx : 0<x) : DifferentiableAt ℝ W x :=
    ((hd.differentiableOn (by decide)) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hp := Bridges.scalePositiveOnInterior Y hXY q hq W hWY
  have hG := KLP2012.Bridges.concavityFromLogScaleRatios W hp hDf (fun r hr=>
    (Bridges.classicalScaleRatioMonotone Y hXY q hq W hWY r hr).mono Ioi_subset_Ici_self)
  have h0 : W 0=0 := by
    simpa only [if_neg hB] using Bridges.scaleOriginExactWithoutStanding X (fun h=>hB h.1) q hq W hW
  have hC : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
      (hW.2.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa only [h0] using hh
  have hS : Standing X 1 := ⟨one_pos,fun h=>(hB h).elim⟩
  obtain ⟨hDom,_,_⟩ := Bridges.scalePairRootDomains X 1 q hS hq
  have hTail : ∀ᶠ θ in atTop,q<X.ψ θ := by
    filter_upwards [eventually_ge_atTop (max 0 (Phi X.ψ q+1))] with θ hθ
    exact (hDom.2 θ ((le_max_left _ _).trans hθ)).1 ((lt_add_one _).trans_le ((le_max_right _ _).trans hθ))
  exact KLP2012.Bridges.derivativeFromSubquadraticExponent W X.ψ q hp
    (hW.2.2.2.1.mono Ioi_subset_Ici_self) hC hG hDf
    (fun θ hθ h=>by simpa only [neg_mul] using hW.2.2.2.2 θ hθ.le h) hTail
    (KLP2012.Bridges.pureJumpSubquadraticExponent X hσ q)
