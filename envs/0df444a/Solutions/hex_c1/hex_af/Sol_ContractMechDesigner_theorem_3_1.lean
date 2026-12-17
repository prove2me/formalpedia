-- Prove2me | solution 1 for ContractMechDesigner.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:26:45.160322+00:00
-- url     : https://prove2.me/submissions/fef0f37e-b060-4307-bb69-272a93c8c72f

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Theorems.hex_cd.hex_44.Thm_ContractMechDesigner_theorem_3_1_part_i
import Theorems.hex_46.hex_c0.Thm_ContractMechDesigner_theorem_3_1_part_ii
import Theorems.hex_c3.hex_83.Thm_ContractMechDesigner_theorem_3_1_part_iii

open MeasureTheory ProbabilityTheory Set
open ContractMechDesigner

theorem solution :
    -- (i) general instances
    (∀ {n m : ℕ} (I : Instance n m), Admissible I → ∀ t : Fin m → ℝ, IsContract t →
      principalUtility I t =
        ∑ i, principalShare I t i *
          ((Measure.pi fun j => contractedLaw I t j) {w | vwmWins (contractedLaw I t) w i}).toReal) ∧
    -- (ii) identical reward profiles
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ), Admissible I → (∀ i, gamma I i = γ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        principalUtility I (linearContract m α) =
          ∑ i, (1 - α) * (∑ j, γ j) *
            ((Measure.pi fun j => contribLaw I j)
              {w | w i ∈ vvDomain (contribLaw I i) ∧
                (1 - α) * (∑ j, γ j) ≤ virtualValue (contribLaw I i) (w i) ∧
                (∀ j, w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) ≤ virtualValue (contribLaw I i) (w i)) ∧
                (∀ j, j < i → w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) < virtualValue (contribLaw I i) (w i))}).toReal) ∧
    -- (iii) identical reward profiles and contribution distributions
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      IsGreatest ((fun z => virtualValue μ z * survival (maxLaw μ n) z) '' vvDomain μ)
        (optimalPayoff I) ∧
      ∀ zStar ∈ vvDomain μ,
        (∀ z ∈ vvDomain μ, virtualValue μ z * survival (maxLaw μ n) z ≤
          virtualValue μ zStar * survival (maxLaw μ n) zStar) →
        ∃ α ∈ Icc (0 : ℝ) 1,
          (∀ t : Fin m → ℝ, IsContract t →
            principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
          ∃ θ : ℝ, (∀ i, IsRevenueMaximizer (contractedLaw I (linearContract m α) i) θ) ∧
            zStar = (1 - α) * (∑ j, γ j) + θ) :=
  ⟨theorem_3_1_part_i, theorem_3_1_part_ii, theorem_3_1_part_iii⟩
