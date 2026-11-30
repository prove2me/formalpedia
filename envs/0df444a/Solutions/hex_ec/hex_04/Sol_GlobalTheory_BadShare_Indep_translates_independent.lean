-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.translates_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:46.246207+00:00
-- url     : https://prove2.me/submissions/809620ad-dfe9-4ff8-8116-e2707aa248b3

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
import Theorems.hex_3c.hex_dc.Thm_GlobalTheory_BadShare_Indep_corner_mul
import Theorems.hex_d9.hex_a7.Thm_GlobalTheory_BadShare_Indep_corner_inv
import Theorems.hex_4b.hex_87.Thm_GlobalTheory_BadShare_Indep_Corner_rowUp
import Theorems.hex_36.hex_51.Thm_GlobalTheory_BadShare_Indep_sum_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M), ∀ (L : Lev g N), L.sharp = false → ∀ (x : M), x ≠ 0 → (∀ u, IsUp g N u → ρ u x = L.chi u • x) → ∀ k : ℕ, k < N → ∀ φ : GG g N → ℂ, (∀ h, φ h ≠ 0 → (∀ a b : Fin N, (k ≤ (a : ℕ) ∨ k ≤ (b : ℕ)) → (h : GG g N).val a b = if a = b then 1 else 0)) → ∑ h, φ h • ρ h x = 0 → ∀ h₀ : GG g N, ∑ u ∈ Finset.univ.filter (fun u : GG g N => IsUp g N u ∧ (∀ a b : Fin N, (k ≤ (a : ℕ) ∨ k ≤ (b : ℕ)) → (u : GG g N).val a b = if a = b then 1 else 0)), φ (h₀ * u) * L.chi u = 0 := by
  intro g _ N M _ _ _ ρ L hL x hx0 hx k hk φ hφ hs h₀
  have hφ' : ∀ h, φ h ≠ 0 → Corner k h := hφ
  by_cases h0 : Corner k h₀
  · have hc : ∀ p, φ (h₀ * p) ≠ 0 → Corner k p := by
      intro p hp
      simpa using corner_mul k _ _ (corner_inv k _ h0) (hφ' _ hp)
    have hs' : ∑ p, φ (h₀ * p) • ρ p x = 0 := by
      have e := Equiv.sum_comp (Equiv.mulLeft h₀) (fun h => φ h • ρ h x)
      have e2 := congrArg (ρ h₀⁻¹) (e.trans hs)
      rw [map_sum, map_zero] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Equiv.coe_mulLeft, map_smul]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
    have := sum_up ρ L hL x hx0 hx k hk (fun p => φ (h₀ * p)) (fun p hp => (hc p hp).rowUp) hs'
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) this
    by_cases e : φ (h₀ * u) = 0
    · simp [e]
    have hu : ∀ a b : Fin N, (k ≤ (a : ℕ) ∨ k ≤ (b : ℕ)) → u.val a b = if a = b then 1 else 0 := hc u e
    by_cases e' : IsUp g N u
    · rw [if_pos ⟨e', hu⟩, if_pos e']
    · rw [if_neg (fun h => e' h.1), if_neg e']
  · refine Finset.sum_eq_zero fun u hu => ?_
    have hu' : Corner k u := (Finset.mem_filter.1 hu).2.2
    have : φ (h₀ * u) = 0 := by
      by_contra e
      apply h0
      simpa using corner_mul k _ _ (hφ' _ e) (corner_inv k _ hu')
    rw [this, zero_mul]
end GlobalTheory.BadShare.Indep
