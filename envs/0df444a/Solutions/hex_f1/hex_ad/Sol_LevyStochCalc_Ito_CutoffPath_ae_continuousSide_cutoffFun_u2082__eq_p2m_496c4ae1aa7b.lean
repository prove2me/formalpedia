-- Prove2me | solution 1 for LevyStochCalc.Ito.CutoffPath.ae_continuousSide_cutoffFun_u2082__eq_p2m_496c4ae1aa7b
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:00.333875+00:00
-- url     : https://prove2.me/submissions/66cd9470-d3ca-4f61-a75c-e5bfe36cf9a2

import Definitions.hex_d8.hex_68.Def_LevyStochCalc_Ito_CutoffPathAgreement_F000
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace LevyStochCalc.Ito.CutoffPath
open LevyStochCalc.Ito.JumpFormulaCutoff
universe u v
variable {Ω : Type u} {n d : ℕ} {E : Type v}
section BrownianTransfer
open MeasureTheory
open LevyStochCalc.Ito.JumpFormula (diffusionIntegrand)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n d : ℕ} {E : Type v}
theorem _root_.solution
    (W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) [ℱ.IsRightContinuous]
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (W.W j) ℱ)
    {Xp : ℝ → Ω → Fin n → ℝ} {coeffs : Setting.JumpDiffusionCoeffs n d E}
    (u : ℝ → (Fin n → ℝ) → ℝ) {T : ℝ} {m : ℕ}
    (hm : 0 < m) (hTm : T < 3 * (m : ℝ)) (hT : 0 < T)
    (hadapt : Adapted ℱ Xp)
    (hright : ∀ (ω : Ω) (s : ℝ),
      Filter.Tendsto (fun r => Xp r ω) (nhdsWithin s (Set.Ioi s)) (nhds (Xp s ω)))
    (hm₁ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s =>
      diffusionIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.σ s (Xp s ω) j))
    (hp₁ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s =>
      diffusionIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.σ s (Xp s ω) j)
    (hq₁ : ∀ (j : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖diffusionIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.σ s (Xp s ω) j‖₊ : ℝ≥0∞) ^ 2
        ∂volume ∂P < ⊤)
    (hm₂ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s =>
      diffusionIntegrand u coeffs.σ s (Xp s ω) j))
    (hp₂ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s =>
      diffusionIntegrand u coeffs.σ s (Xp s ω) j)
    (hq₂ : ∀ (j : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖diffusionIntegrand u coeffs.σ s (Xp s ω) j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      (cutoffFun₂ u (2 * (m : ℝ)) T (Xp T ω) - cutoffFun₂ u (2 * (m : ℝ)) 0 (Xp 0 ω)
          - (∫ s in Set.Icc (0 : ℝ) T,
              JumpFormula.driftIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs s (Xp s ω))
          - LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱW
              (fun s ω => diffusionIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.σ s (Xp s ω))
              hm₁ hp₁ hq₁ T ω)
        = u T (Xp T ω) - u 0 (Xp 0 ω)
          - (∫ s in Set.Icc (0 : ℝ) T, JumpFormula.driftIntegrand u coeffs s (Xp s ω))
          - LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱW
              (fun s ω => diffusionIntegrand u coeffs.σ s (Xp s ω)) hm₂ hp₂ hq₂ T ω := by
  filter_upwards [multidimIntegral_cutoffFun₂_eq_of_mem W ℱ hℱW u hm hTm hT hadapt hright
    hm₁ hp₁ hq₁ hm₂ hp₂ hq₂] with ω hbro hb
  have hend : ∀ s ∈ Set.Icc (0 : ℝ) T,
      cutoffFun₂ u (2 * (m : ℝ)) s (Xp s ω) = u s (Xp s ω) :=
    fun s hs => (integrands_cutoffFun₂_eq_of_boundedPath (coeffs := coeffs) u hm hTm hb hs).2.2.1
  have hdr : (∫ s in Set.Icc (0 : ℝ) T,
        JumpFormula.driftIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs s (Xp s ω))
      = ∫ s in Set.Icc (0 : ℝ) T, JumpFormula.driftIntegrand u coeffs s (Xp s ω) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs =>
      (integrands_cutoffFun₂_eq_of_boundedPath u hm hTm hb hs).1
  rw [hdr, hbro hb, hend T ⟨hT.le, le_rfl⟩, hend 0 ⟨le_rfl, hT.le⟩]
end BrownianTransfer
open LevyStochCalc.Ito.JumpSplitting (leftLimPathAt tendsto_nhdsLT_leftLimPathAt jumpSumLeftAt
  ae_exists_atomEnum_jump_eq_gamma)
section JumpTransfer
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type v} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
  [MeasurableSingletonClass E] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
end JumpTransfer
end LevyStochCalc.Ito.CutoffPath
