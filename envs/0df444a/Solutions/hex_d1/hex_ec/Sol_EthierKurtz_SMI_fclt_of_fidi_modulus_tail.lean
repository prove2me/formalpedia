-- Prove2me | solution 1 for EthierKurtz.SMI.fclt_of_fidi_modulus_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:42:12.951193+00:00
-- url     : https://prove2.me/submissions/637788f3-bc2e-424a-acee-0d4630ed6398

import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian
import Theorems.hex_75.hex_8e.Thm_EthierKurtz_SMI_brownian_fidi_growth
import Theorems.hex_f4.hex_1d.Thm_EthierKurtz_SMI_coupling_of_fidi_modulus_tail
import Theorems.hex_c9.hex_88.Thm_EthierKurtz_SMI_cgauss_of_coupling

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

open EthierKurtz in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (hzero : ∀ n ω, X n 0 ω = 0)
    (hgrowth : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X n t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (v : ℝ) (hv : 0 ≤ v)
    (hfidi : ∀ (q : ℕ) (t : Fin q → ℝ≥0),
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => X n (t i) ω)) atTop
        id (fun _ => P)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
          (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))))
    (hmod : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |X n s ω - X n t ω|} ≤ ENNReal.ofReal η)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} ≤ ENNReal.ofReal η) :
    ConvergesToContinuousGaussian (fun _ : ℕ => P)
      (fun n t ω => WithLp.toLp 2 (fun _ : Fin 1 => X n t ω)) (fun t _ _ => (t : ℝ) * v) := by
  obtain ⟨Ω', _, P', W, hP', hWm, hWc, hW0, hWg, hWlaw⟩ :=
    EthierKurtz.SMI.brownian_fidi_growth v hv
  have hcoup := EthierKurtz.SMI.coupling_of_fidi_modulus_tail P X hmeas hcadlag hzero hgrowth v hv
    hfidi hmod htail P' W hWm hWc hW0 hWg hWlaw
  exact EthierKurtz.SMI.cgauss_of_coupling P X hmeas hcadlag v hv P' W hWm hWc hWlaw hcoup
