-- Prove2me | solution 1 for ChanceStateCtrl.General.proposition_2_6_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:53:47.860071+00:00
-- url     : https://prove2.me/submissions/11f7b97c-4ac7-4a46-946d-c60753f10684

import Mathlib
import Definitions.hex_7d.hex_f6.Def_ChanceStateCtrl_General_Setting
import Definitions.hex_87.hex_e8.Def_ChanceStateCtrl_General_Radial
import Theorems.hex_7e.hex_8a.Thm_ChanceStateCtrl_General_proposition_2_6_a
import Theorems.hex_ff.hex_19.Thm_ChanceStateCtrl_General_theorem_2_2_subdiff
import Theorems.hex_96.hex_2c.Thm_ChanceStateCtrl_General_theorem_2_4
open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder Pointwise
open ChanceStateCtrl.General

theorem solution {Ω U : Type*} [MeasurableSpace Ω] [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin m)) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (g : U → EuclideanSpace ℝ (Fin m) → ℝ) (hA : Assumption21 P ξ Sigma g)
    (hg_jc : ConvexOn ℝ Set.univ (Function.uncurry g))
    (F : U → ℝ) (hF_convex : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hslater : ∃ uh : U, p < probFn P ξ g uh)
    (us : U) (hfeas : p ≤ probFn P ξ g us) (h10 : g us 0 < 0)
    (h12 : ModerateGrowth g Sigma us ∨ Bornology.IsBounded {z | g us z ≤ 0}) :
    (IsSolution {u | p ≤ probFn P ξ g u} F us →
      ∃ lam : ℝ, 0 ≤ lam ∧
        (∃ x ∈ aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) us),
          fderiv ℝ F us = lam • x) ∧
        p ≤ probFn P ξ g us ∧ lam * (probFn P ξ g us - p) = 0) ∧
    ((sphereLaw m {v | ¬ (clarkeSubdiff (fun u => radialProb Sigma g u v) us).Subsingleton} = 0 ∨
        Bornology.IsBounded {z | g us z ≤ 0}) →
      (∃ lam : ℝ, 0 ≤ lam ∧
        (∃ x ∈ aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) us),
          fderiv ℝ F us = lam • x) ∧
        p ≤ probFn P ξ g us ∧ lam * (probFn P ξ g us - p) = 0) →
      IsSolution {u | p ≤ probFn P ξ g u} F us) := by
  have hA6 := proposition_2_6_a P ξ Sigma g hA hg_jc F hF_convex hF_diff p hp hslater us hfeas h10 h12
  have h22 := theorem_2_2_subdiff P ξ Sigma g hA us h10 h12
  refine ⟨fun hsol => ?_, fun hcase hkkt => ?_⟩
  · obtain ⟨lam, hlam, ⟨x, hx, hFx⟩, hpf, hcs⟩ := hA6.1 hsol
    exact ⟨lam, hlam, ⟨x, h22.1 hx, hFx⟩, hpf, hcs⟩
  · have heq : clarkeSubdiff (probFn P ξ g) us =
        aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) us) := by
      rcases hcase with hnull | hbdd
      · exact (h22.2 hnull).2
      · exact theorem_2_4 P ξ Sigma g hA hg_jc us h10 hbdd
    obtain ⟨lam, hlam, ⟨x, hx, hFx⟩, hpf, hcs⟩ := hkkt
    exact hA6.2 ⟨lam, hlam, ⟨x, heq ▸ hx, hFx⟩, hpf, hcs⟩
