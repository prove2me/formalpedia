-- Prove2me | solution 1 for GlobalTheory.LagVac.schr_ind
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:03.09364+00:00
-- url     : https://prove2.me/submissions/312d9762-22a0-4856-8717-c7fd2ebb47a1

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {κ : Type} [Fintype κ]
variable [Invertible (2 : k)] (ψ : AddChar k ℂ)
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (hψ : ∀ y ∈ 𝒪[k], ψ y = 1) (w : (κ → k) × (κ → k)) (h1 : ∀ i, w.1 i ∈ 𝒪[k])
    (h2 : ∀ i, ⅟(2 : k) * w.2 i ∈ 𝒪[k]) :
    schr ψ w (Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ))) =
      Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ)) := by
  funext x
  have h3 : ∀ i, w.2 i ∈ 𝒪[k] := fun i => by
    have := add_mem (h2 i) (h2 i)
    rwa [← add_mul, invOf_two_add_invOf_two, one_mul] at this
  unfold schr
  by_cases hx : x ∈ {y : κ → k | ∀ r, y r ∈ 𝒪[k]}
  · have hx' : x + w.1 ∈ {y : κ → k | ∀ r, y r ∈ 𝒪[k]} := fun r => add_mem (hx r) (h1 r)
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', mul_one]
    refine hψ _ (add_mem (Subring.sum_mem _ fun i _ => mul_mem (hx i) (h3 i)) ?_)
    rw [dotProduct, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (h1 i) (h2 i)
  · have hx' : x + w.1 ∉ {y : κ → k | ∀ r, y r ∈ 𝒪[k]} := fun h => hx fun r => by
      simpa using sub_mem (h r) (h1 r)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero]
