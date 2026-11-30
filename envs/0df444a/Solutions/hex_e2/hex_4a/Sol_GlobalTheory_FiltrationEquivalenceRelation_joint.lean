-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:52:11.455209+00:00
-- url     : https://prove2.me/submissions/170a9346-4be5-4462-8a66-45d67dbfde22

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {ι : Type} (f : ι → Module.End ℂ V) (hc : ∀ i j x, f i (f j x) = f j (f i x)) :
    ∀ (n : ℕ) (S : Submodule ℂ V), FiniteDimensional ℂ S → Module.finrank ℂ S = n → S ≠ ⊥ →
      (∀ i, ∀ x ∈ S, f i x ∈ S) → ∃ v ∈ S, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i v = c • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hfd hn hS hst
    by_cases h : ∀ i, ∃ c : ℂ, ∀ x ∈ S, f i x = c • x
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
      exact ⟨v, hv, hv0, fun i => (h i).imp fun c hc => hc v hv⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨c, v, hv, hv0, hfv⟩ := exists_eig (f i) S hS (hst i)
      obtain ⟨x, hx, hx'⟩ := hi c
      have hlt : S ⊓ (f i).eigenspace c < S := by
        refine lt_of_le_of_ne inf_le_left fun h => hx' ?_
        rw [← h] at hx
        exact Module.End.mem_eigenspace_iff.mp hx.2
      haveI : FiniteDimensional ℂ ↥(S ⊓ (f i).eigenspace c) := Submodule.finiteDimensional_of_le hlt.le
      obtain ⟨w, hw, hw0, hw'⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) (S ⊓ (f i).eigenspace c)
        inferInstance rfl
        (fun h => hv0 (by
          have : v ∈ S ⊓ (f i).eigenspace c := ⟨hv, Module.End.mem_eigenspace_iff.mpr hfv⟩
          rwa [h, Submodule.mem_bot] at this))
        (fun j y hy => ⟨hst j y hy.1, Module.End.mem_eigenspace_iff.mpr (by
          rw [hc, Module.End.mem_eigenspace_iff.mp hy.2, map_smul])⟩)
      exact ⟨w, hw.1, hw0, hw'⟩
end GlobalTheory.FiltrationEquivalenceRelation
