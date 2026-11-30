-- Prove2me | solution 1 for BosonicResources.main_results
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T06:57:08.108996+00:00
-- url     : https://prove2.me/submissions/733798eb-f65d-4b2a-928a-0d4b486fa06e

import Mathlib
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_8d.hex_ea.Def_BosonicLearn_successProb
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_6a.hex_27.Def_BosonicResources_IsClassical
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
import Theorems.hex_b1.hex_56.Thm_BosonicResources_theorem_2
import Theorems.hex_62.hex_c2.Thm_BosonicResources_theorem_3
import Theorems.hex_18.hex_6a.Thm_BosonicResources_theorem_4
import Theorems.hex_bd.hex_29.Thm_BosonicResources_theorem_5
import Theorems.hex_f9.hex_90.Thm_BosonicResources_theorem_7
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-- The goal of the mission is the conjunction of the statements of Theorems 2, 3, 4, 5 and 7 of
arXiv:2603.18136; each conjunct is the corresponding published theorem. -/
theorem solution :
    -- 1. Theorem 2 (classical measurements, passive states): N ≥ c n³/ε²
    (∃ c : ℝ, 0 < c ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 36 →
       ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
         IsClassical P →
         (∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
             (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
           IsPassive ρ → IsGaussianState ρ μ S →
           (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
         c * ((n : ℝ) ^ 3 / ε ^ 2) ≤ N) ∧
    -- 2. Theorem 3 (arbitrary measurements): N ≥ c n²/ε², and N ≥ c n²/(ε² log(n/ε)) for pure states
    (∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
       ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
         ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
             IsGaussianState ρ 0 S →
             (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
           c * ((n : ℝ) ^ 2 / ε ^ 2) ≤ N) ∧
         ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
             IsPure ρ → IsGaussianState ρ 0 S →
             (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
           c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N)) ∧
    -- 3. Theorem 4 (heterodyne measurements): N ≥ c Ē² n³/ε²
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
       ∀ (N : ℕ) (Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
         (est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n)))),
         IsMarkovKernel est →
         (∀ (t : Fin N) (x : Fin t → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
           IsGaussianMeasurement (Sch.povm t x)
             ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) →
         (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
           IsGaussianState ρ 0 S →
           (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) →
         c * (E ^ 2 * (n : ℝ) ^ 3 / ε ^ 2) ≤ N) ∧
    -- 4. Theorem 5 (pure states, adaptive single-copy Gaussian measurements): N ≤ C (n²/ε² + (n + log log log Ē) log log Ē)
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 16 ≤ E →
       ∃ N : ℕ, (N : ℝ) ≤ C * ((n : ℝ) ^ 2 / ε ^ 2 +
           ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
         ∃ Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
           ∃ est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n))),
             IsMarkovKernel est ∧
             ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
                 (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
               IsPure ρ → IsGaussianState ρ μ S →
               (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
               ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) ∧
    -- 5. Theorem 7 (one mode, non-adaptive single-copy Gaussian measurements): N ≥ c Ē/ε² and N ≤ C Ē log Ē/ε²
    ((∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∀ E : ℝ, E₀ ≤ E → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
       ∀ (N : ℕ) (Λ : Type) [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
         (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
         IsMarkovKernel est →
         (∀ (ρ : State (Occupation (Fin 1))) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
           IsGaussianState ρ 0 S →
           (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) →
         c * (E / ε ^ 2) ≤ N) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0 < ε → ε < 1 →
       ∃ N : ℕ, (N : ℝ) ≤ C * (E * Real.log E / ε ^ 2) ∧
         ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
           (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
           IsMarkovKernel est ∧
           ∀ (ρ : State (Occupation (Fin 1))) (μ : Fin 1 ⊕ Fin 1 → ℝ)
               (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
             IsGaussianState ρ μ S →
             (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε)) :=
  ⟨theorem_2, theorem_3, theorem_4, theorem_5, theorem_7⟩
