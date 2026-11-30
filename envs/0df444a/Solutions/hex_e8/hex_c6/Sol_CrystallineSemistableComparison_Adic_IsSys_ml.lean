-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:03.674609+00:00
-- url     : https://prove2.me/submissions/c0bff624-b2e9-4d7e-80c2-7deab5262663

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Theorems.hex_c2.hex_bb.Thm_CrystallineSemistableComparison_Adic_IsSys_exists_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS
namespace CrystallineSemistableComparison.Adic.IsSys
theorem _root_.solution (k : ℕ) : ∃ a, ∀ z : A (k + a), ∃ y ∈ S, y k = ρ (k + a) k z := by
  have := hA.fin k
  have anti : ∀ m n, k ≤ n → n ≤ m → Set.range (ρ m k) ⊆ Set.range (ρ n k) := by
    rintro m n hk hn _ ⟨z, rfl⟩
    exact ⟨ρ m n z, hA.trans _ _ _ _ hk hn⟩
  obtain ⟨a, ha⟩ : ∃ a, ∀ b, (Set.range (ρ (k + a) k)).ncard ≤ (Set.range (ρ (k + b) k)).ncard := by
    classical
    have hex : ∃ n, ∃ b, (Set.range (ρ (k + b) k)).ncard = n := ⟨_, 0, rfl⟩
    obtain ⟨b, hb⟩ := Nat.find_spec hex
    exact ⟨b, fun b' => hb ▸ Nat.find_min' hex ⟨b', rfl⟩⟩
  have stab : ∀ m, k + a ≤ m → Set.range (ρ (k + a) k) ⊆ Set.range (ρ m k) := by
    intro m hm
    have h1 := anti m (k + a) (by omega) hm
    have h2 : (Set.range (ρ (k + a) k)).ncard ≤ (Set.range (ρ m k)).ncard := by
      have := ha (m - k)
      rwa [show k + (m - k) = m by omega] at this
    rw [Set.eq_of_subset_of_ncard_le h1 h2]
  refine ⟨a, fun z => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hA.exists_sec (fun m w => k ≤ m → ρ m k w = ρ (k + a) k z)
    (fun m n w h hw hk => by
      rw [hA.trans _ _ _ _ hk h, hw (hk.trans h)])
    (fun m => by
      rcases le_total m (k + a) with h | h
      · exact ⟨ρ (k + a) m z, fun hk => hA.trans _ _ _ _ hk h⟩
      · obtain ⟨w, hw⟩ := stab m h ⟨z, rfl⟩
        exact ⟨w, fun _ => hw⟩)
  refine ⟨y, (hS y).2 hy', ?_⟩
  have := hy k le_rfl
  rwa [hA.id] at this
end CrystallineSemistableComparison.Adic.IsSys
