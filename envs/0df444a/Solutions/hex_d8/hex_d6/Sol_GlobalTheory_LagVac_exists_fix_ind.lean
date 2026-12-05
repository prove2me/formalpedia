-- Prove2me | solution 1 for GlobalTheory.LagVac.exists_fix_ind
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:42.839291+00:00
-- url     : https://prove2.me/submissions/b4ae3b8a-c656-4e13-9a87-4eb39dd47e2a

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_bc.hex_e0.Thm_GlobalTheory_LagVac_exists_denom_lin
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LagVac_schr_ind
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
theorem solution (hψ : ∀ y ∈ 𝒪[k], ψ y = 1) {Y Y' : Type} [Fintype Y] [Fintype Y']
    (w : Matrix Y Y' k →+ (κ → k) × (κ → k)) (hw : ∀ (c : k) u, w (c • u) = c • w u) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : Matrix Y Y' k, (∀ r q, u r q ∈ 𝒪[k]) →
      schr ψ (w (N • u)) (Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ))) =
        Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ)) := by
  let l : κ ⊕ κ → Matrix Y Y' k →+ k := Sum.elim
    (fun i => AddMonoidHom.mk' (fun u => (w u).1 i) fun a b => by simp)
    (fun i => AddMonoidHom.mk' (fun u => ⅟(2 : k) * (w u).2 i) fun a b => by simp [mul_add])
  obtain ⟨N, hN, h⟩ := exists_denom_lin l (by
    rintro (i | i) c u
    · simp [l, hw]
    · simp [l, hw, mul_left_comm])
  refine ⟨N, hN, fun u hu => schr_ind ψ hψ _ (fun i => ?_) fun i => ?_⟩
  · simpa [l] using h (Sum.inl i) u hu
  · have := h (Sum.inr i) u hu
    simpa [l, mul_left_comm] using this
