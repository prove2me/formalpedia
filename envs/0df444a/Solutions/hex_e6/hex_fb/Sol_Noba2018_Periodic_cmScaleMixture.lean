-- Prove2me | solution 1 for Noba2018.Periodic.cmScaleMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:28.658615+00:00
-- url     : https://prove2.me/submissions/1cb4a9d7-59a5-402f-bd82-6aa525e7b1ed

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fc.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
import Theorems.hex_df.hex_17.Thm_Noba2018_Periodic_levyDensityExponentReduced
import Theorems.hex_30.hex_64.Thm_Noba2018_Periodic_levyBernsteinWitness
import Theorems.hex_9d.hex_ee.Thm_Noba2018_Periodic_pickReductionFromBernstein
import Theorems.hex_d3.hex_06.Thm_Noba2018_Periodic_pickReciprocal
import Theorems.hex_f6.hex_74.Thm_Noba2018_Periodic_compactStieltjesFromPick
import Theorems.hex_44.hex_05.Thm_Noba2018_Periodic_scaleResolventFromPick
import Theorems.hex_2d.hex_12.Thm_Noba2018_Periodic_scaleMixtureFromLaplaceResolvent

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Source-faithful ordinary scale mixture, obtained from the model's actual
completely monotone Lévy density via Bernstein and the compact Stieltjes theorem. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hα : 0 < phi L q) (hroot : L.ψ (phi L q) = q)
    (hdom : ∀ s > phi L q, q < L.ψ s) :
    0 < deriv L.ψ (phi L q) ∧ ∃ μ : Measure ℝ, ScaleMixture L q W μ ∧
      IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = q⁻¹ - (phi L q*deriv L.ψ (phi L q))⁻¹ := by
  let a := phi L q
  rcases hcm with ⟨π,hπ,hπcm⟩
  have hπcm' : StochasticOrders.LaplaceTransform.CompletelyMonotone π :=
    ⟨hπcm.1.of_le le_top,hπcm.2⟩
  have hB := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation π hπcm' 
  have hπtail := (levyDensityExponentReduced L π hπ a hα).1
  obtain ⟨η,hηfin,hη,hηI,hηR⟩ := levyBernsteinWitness π hπ.2.1 hπcm hπtail hB
  letI : SigmaFinite η := hηfin
  obtain ⟨ν,hνfin,hν,hνR⟩ := pickReductionFromBernstein L π hπ η hη hηI hηR a hα
  letI : IsFiniteMeasure ν := hνfin
  have hG (s : ℝ) (hs : 0 < s) (hsa : s ≠ a) : (L.ψ s-q)/(s-a) =
      q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂ν := by
    have hRootA : L.ψ a = q := hroot
    simpa only [hRootA] using hνR s hs hsa
  let d := q/a
  let k := L.σ^2/2
  let R (z : ℂ) := ((d:ℂ)+(k:ℂ)*z+∫ t, z*(1+(t:ℂ))/(z+(t:ℂ)) ∂ν)⁻¹
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨hRa,hRn,hRp,hRR⟩ := pickReciprocal ν hν d k (div_pos hq hα) hk
  obtain ⟨c,κ,u,hc,hκ,hu,huI,hKi,hKr⟩ := compactStieltjesFromPick R hRa hRn
    (fun x hx => let ⟨H,I,J⟩ := hRp x hx; ⟨H,I,J.le⟩)
  letI : IsFiniteMeasure κ := hκ
  have hReal (s : ℝ) (hs : 0 < s) : (q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂ν)⁻¹ =
      c+∫ x, (1+(s-1)*u x)⁻¹ ∂κ := by
    have hr : (R (s:ℂ)).re = _ := hRR s hs
    rw [← hr]
    exact hKr s hs
  obtain ⟨μ,hμfin,hμP,hδ,hS,hInv,hI⟩ :=
    scaleResolventFromPick L q a hq hα hroot hdom ν hν hG κ u hu huI c hc hKi hReal
  letI : IsFiniteMeasure μ := hμfin
  exact ⟨hδ,μ,scaleMixtureFromLaplaceResolvent L q W hW hα hδ hdom μ hμP hS,hInv,hI⟩

#print axioms solution
