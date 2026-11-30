-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.exists_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:09.121987+00:00
-- url     : https://prove2.me/submissions/3cedd772-e93d-4468-837e-65d5bc40f0cc

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_0c.hex_59.Thm_GlobalTheory_RealPeriodCocycle_exists_solution_direction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {U : Set E}
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (hU : IsOpen U) (a : Fin g → Pt E g → ℂ)
    (ha : ∀ k, DifferentiableOn ℂ (a k) (cov U g))
    (hc : ∀ k j, ∀ P ∈ cov U g,
      a k (P.1, P.2 + Pi.single j 1) + a j P = a j (P.1, P.2 + Pi.single k 1) + a k P) :
    ∃ ψ : Pt E g → ℂ, DifferentiableOn ℂ ψ (cov U g) ∧
      ∀ k, ∀ P ∈ cov U g, ψ (P.1, P.2 + Pi.single k 1) = ψ P + a k P := by
  classical
  have key : ∀ s : Finset (Fin g), ∃ ψ : Pt E g → ℂ, DifferentiableOn ℂ ψ (cov U g) ∧
      ∀ k ∈ s, ∀ P ∈ cov U g, ψ (P.1, P.2 + Pi.single k 1) = ψ P + a k P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, differentiableOn_const _, by simp⟩
    | insert m s hm ih =>
      obtain ⟨ψ, hψ, hs⟩ := ih
      have hψ' : DifferentiableOn ℂ (fun P : Pt E g => ψ (P.1, P.2 + Pi.single m 1)) (cov U g) :=
        hψ.comp (f := fun P : Pt E g => ((P.1, P.2 + Pi.single m 1) : Pt E g)) (by fun_prop)
          fun P hP => ⟨hP.1, trivial⟩
      obtain ⟨φ, hφ, h1, h2⟩ := exists_solution_direction hU m
        (b := fun P => a m P - (ψ (P.1, P.2 + Pi.single m 1) - ψ P)) ((ha m).sub (hψ'.sub hψ))
      refine ⟨fun P => ψ P + φ P, hψ.add hφ, fun k hk P hP => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simp only [h1 P hP]; ring
      · have hkm : k ≠ m := fun h => hm (h ▸ hk)
        have h3 := h2 k hkm (fun Q hQ => by
          have e1 := hs k hk Q hQ
          have e2 := hs k hk (Q.1, Q.2 + Pi.single m 1) ⟨hQ.1, trivial⟩
          have e3 := hc k m Q hQ
          simp only at e2 ⊢
          rw [add_right_comm Q.2, e1, e2]
          linear_combination -e3) P hP
        simp only [h3, hs k hk P hP]; ring
  obtain ⟨ψ, h1, h2⟩ := key Finset.univ
  exact ⟨ψ, h1, fun k => h2 k (Finset.mem_univ k)⟩
end GlobalTheory.RealPeriodCocycle
