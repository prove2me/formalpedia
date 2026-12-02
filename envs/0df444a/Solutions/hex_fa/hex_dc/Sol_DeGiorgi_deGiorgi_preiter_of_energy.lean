-- Prove2me | solution 1 for DeGiorgi.deGiorgi_preiter_of_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:31.261852+00:00
-- url     : https://prove2.me/submissions/77bd7724-4973-41ed-be79-09e9b83070f7

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_99.hex_83.Thm_DeGiorgi_superlevel_measureReal_le_integral_posPart
import Theorems.hex_09.hex_c9.Thm_DeGiorgi_deGiorgi_preiter_abstract

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {d : ℕ} (hd : 0 < (d : ℝ))
    {u : α → ℝ} {θ lam : ℝ}
    {Ilam Iθ G Csob Cenergy : ℝ}
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob) (hCenergy : 0 ≤ Cenergy)
    (hIθ : 0 ≤ Iθ)
    (hint : Integrable (fun x => |positivePartSub u θ x| ^ 2) μ)
    (hsob :
      Ilam ≤ Csob * G * (μ.real {x | lam < u x}) ^ (2 / (d : ℝ)))
    (henergy :
      G ≤ Cenergy * Iθ)
    (hIθ_bound :
      ∫ x, |positivePartSub u θ x| ^ 2 ∂μ ≤ Iθ) :
    Ilam ≤
      Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
  have hm_nonneg : 0 ≤ μ.real {x | lam < u x} := measureReal_nonneg
  have hmeasure0 :
      μ.real {x | lam < u x} ≤
        ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ :=
    superlevel_measureReal_le_integral_posPart hθl hint
  have hmeasure :
      μ.real {x | lam < u x} ≤ ((lam - θ) ^ 2)⁻¹ * Iθ := by
    calc
      μ.real {x | lam < u x}
          ≤ ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ := hmeasure0
      _ ≤ ((lam - θ) ^ 2)⁻¹ * Iθ := by
        gcongr
  exact deGiorgi_preiter_abstract hd hCsob hCenergy hIθ hm_nonneg hsob hmeasure henergy
end DeGiorgi
