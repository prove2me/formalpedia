-- Prove2me | solution 1 for Mata2024.Bridges.positiveAverageWithSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:45:07.586256+00:00
-- url     : https://prove2.me/submissions/278ccad6-9904-4ac3-a9d9-2faf721c6bf6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Theorems.hex_9c.hex_58.Thm_Noba2021_Bridges_positiveAverageDensityDerivative
import Theorems.hex_80.hex_16.Thm_Noba2021_Bridges_positiveAverageSecondDensityDerivative
import Theorems.hex_1e.hex_0f.Thm_Noba2021_Bridges_averagedGeneratorCommutation
import Theorems.hex_43.hex_d2.Thm_Noba2021_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q ε : ℝ) (hε : 0 < ε)
    (p : ℝ → ℝ) (hp : MonotoneOn p (Ici 0))
    (h : ∀ x > 0, generator M w d e x-q*w x+p x ≤ 0) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    ∀ x ≥ 0, Integrable (jumpIntegrand A (deriv A) x) M.ν ∧
      generator M A (deriv A) (deriv (deriv A)) x-q*A x+p x ≤ 0 := by
  classical
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
  let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
  let C (x : ℝ) := (∫ s in ε..2*ε, e (x+s))/ε
  let f := if BV M then (fun _ : ℝ => (0:ℝ)) else e
  let S := Ioc ε (2*ε)
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict S : Measure ℝ)
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν ⟨M.triplet.1,M.triplet.2.1⟩
  have he : ε ≤ 2*ε := by linarith
  obtain ⟨hPm,hμ,hInt,hAvg⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hPm
  have hwI (y : ℝ) : Integrable (fun s => w (y+s)) μ :=
    hInt _ ((hw.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  have hA : (fun y : ℝ => ∫ s, w (y+s) ∂μ)=A := funext (fun y => hAvg _)
  intro x hx
  have hLo : 0 < x+ε := by linarith
  have hHi : 0 < x+2*ε := by linarith
  have hOrd : x+ε≤x+2*ε := by linarith
  have hID : Integrable (fun s => d (x+s)) μ := by
    apply hInt
    simpa only [add_sub_cancel_left] using (hw₁.2.1.2.2 _ hLo _ hHi hOrd).1.comp_add_left x
  have hIE : Integrable (fun s => f (x+s)) μ := by
    by_cases hB : BV M
    · simp [f,hB]
    · have hE := ((hw₂ hB).2.2.2.2.2 _ hLo _ hHi hOrd).1
      simp only [f,if_neg hB]
      apply hInt
      simpa only [add_sub_cancel_left] using hE.comp_add_left x
  have hJ := Noba2021.Bridges.shiftedJumpProductIntegrable M hBig w d e hw₁ hw₂ L hw x ε hx hε μ hμ
  have H := Noba2021.Bridges.averagedGeneratorCommutation M μ q x w d f hwI hID hIE hJ
  dsimp only at H
  have hB : (∫ s, d (x+s) ∂μ)=deriv A x := by
    rw [hAvg]
    exact ((Noba2021.Bridges.positiveAverageDensityDerivative w d ε hε hw₁.1 hw₁.2.1) x hx).deriv.symm
  have HG (y : ℝ) : generator M w d f y = generator M w d e y := by
    by_cases hBV : BV M
    · have hZ : M.σ2=0 := hBV.1
      simp [generator,hZ]
    · simp [f,hBV]
  have hGen : generator M A (deriv A) (fun y => ∫ s, f (y+s) ∂μ) x =
      generator M A (deriv A) (deriv (deriv A)) x := by
    by_cases hBV : BV M
    · have hZ : M.σ2=0 := hBV.1
      simp [generator,hZ]
    · have HD := (Noba2021.Bridges.positiveAverageSecondDensityDerivative w d e ε hε (hw₂ hBV)) x hx
      have hCe : (∫ s, f (x+s) ∂μ)=deriv (deriv A) x := by
        simp only [f,if_neg hBV]
        rw [hAvg]
        exact HD.2.deriv.symm
      unfold generator
      dsimp only
      rw [hCe]
  let D (y : ℝ) := ∫ s, d (y+s) ∂μ
  let G (y : ℝ) := ∫ s, f (y+s) ∂μ
  have hAx : (∫ s, w (x+s) ∂μ)=A x := congrFun hA x
  rw [hA,hAx] at H
  change Integrable (jumpIntegrand A D x) M.ν ∧
    generator M A D G x-q*A x = ∫ s, generator M w d f (x+s)-q*w (x+s) ∂μ at H
  have hDx : D x=deriv A x := hB
  have hJx : jumpIntegrand A D x=jumpIntegrand A (deriv A) x := by
    funext z; unfold jumpIntegrand; rw [hDx]
  have hgx : generator M A D G x=generator M A (deriv A) G x := by
    unfold generator
    rw [hDx,hJx]
  rw [hJx,hgx,hGen] at H
  refine ⟨H.1,?_⟩
  change generator M A (deriv A) (deriv (deriv A)) x-q*A x+p x ≤ 0
  rw [H.2]
  have hi : Integrable (fun s => generator M w d f (x+s)-q*w (x+s)) μ :=
    (((hID.const_mul M.γ).add (hIE.const_mul ((M.σ2 : ℝ)/2))).add hJ.integral_prod_left).sub ((hwI x).const_mul q)
  have heq : (∫ s, generator M w d f (x+s)-q*w (x+s) ∂μ) + p x =
      ∫ s, generator M w d f (x+s)-q*w (x+s)+p x ∂μ := by
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [heq]
  apply integral_nonpos_of_ae
  filter_upwards [hμ] with s hs
  rw [HG]
  have hxs : 0 < x+s := by have H := hs.1; linarith
  have H := hp hx hxs.le (by have hpos := hs.1; linarith)
  change generator M w d e (x+s)-q*w (x+s)+p x ≤ 0
  exact (add_le_add_right H _).trans (h _ hxs)
