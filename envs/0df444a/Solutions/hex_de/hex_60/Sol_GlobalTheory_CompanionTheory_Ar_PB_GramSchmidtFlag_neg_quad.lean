-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.neg_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:21.290041+00:00
-- url     : https://prove2.me/submissions/cc9aced5-9ba2-41ce-bb2b-84d64afd7d82

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_23.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_sum_eq_sum_subtype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (d : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (n : ℕ)
    (hneg : (-gramHead d n g).PosDef) (y : Fin N → ℂ) (hy : y ≠ 0)
    (hs : ∀ a : Fin N, n ≤ (a : ℕ) → y a = 0) :
    (star y ⬝ᵥ (gramOf d g *ᵥ y)).re < 0 := by
  let x : {a : Fin N // (a : ℕ) < n} → ℂ := fun a => y a
  have hx : x ≠ 0 := by
    intro h
    apply hy
    ext a
    by_cases ha : (a : ℕ) < n
    · exact congrFun h ⟨a, ha⟩
    · exact hs a (not_lt.1 ha)
  have h1 := hneg.dotProduct_mulVec_pos hx
  have h3 : ∀ a : {a : Fin N // (a : ℕ) < n},
      (gramHead d n g *ᵥ x) a = (gramOf d g *ᵥ y) a := by
    intro a
    simp only [mulVec, dotProduct]
    rw [sum_eq_sum_subtype (fun b : Fin N => (b : ℕ) < n) (fun b => gramOf d g a b * y b)
      (fun b hb => by simp [hs b (not_lt.1 hb)])]
    rfl
  have h2 : star x ⬝ᵥ (gramHead d n g *ᵥ x) = star y ⬝ᵥ (gramOf d g *ᵥ y) := by
    conv_rhs => rw [dotProduct]
    rw [sum_eq_sum_subtype (fun b : Fin N => (b : ℕ) < n)
      (fun b => (star y) b * (gramOf d g *ᵥ y) b)
      (fun b hb => by simp [hs b (not_lt.1 hb)])]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h3]
    rfl
  rw [neg_mulVec, dotProduct_neg, h2] at h1
  have := (Complex.lt_def.1 h1).1
  simpa using this
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
