-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.sub_oneE_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:48:57.07928+00:00
-- url     : https://prove2.me/submissions/fa0b2bd7-726d-49af-bc9d-766a02df40cd

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {n d : ℕ} {S : Finset (Fin d)} {g : Gam n d}
    (hg : g ∈ (cone S : AddSubmonoid (Gam n d))) (ht : 1 ≤ tdeg g) (k : Fin d)
    (hk : k ∈ S ∨ 1 ≤ g (Sum.inr k)) :
    g - oneE (Sum.inr k) ∈ (cone S : AddSubmonoid (Gam n d)) := by
  have hg' : (∀ l, 0 ≤ g (Sum.inl l)) ∧ (∀ j, j ∉ S → 0 ≤ g (Sum.inr j)) ∧ 0 ≤ tdeg g := hg
  obtain ⟨h1, h2, _⟩ := hg'
  show (∀ l, 0 ≤ (g - oneE (Sum.inr k) : Gam n d) (Sum.inl l)) ∧
    (∀ j, j ∉ S → 0 ≤ (g - oneE (Sum.inr k) : Gam n d) (Sum.inr j)) ∧ 0 ≤ tdeg (g - oneE (Sum.inr k))
  refine ⟨fun l => ?_, fun j hj => ?_, ?_⟩
  · simp only [oneE, Pi.sub_apply]
    rw [Pi.single_eq_of_ne Sum.inl_ne_inr, sub_zero]
    exact h1 l
  · by_cases hjk : j = k
    · subst hjk
      have h1' : 1 ≤ g (Sum.inr j) := hk.resolve_left hj
      simp only [oneE, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [oneE, Pi.sub_apply]
      rw [Pi.single_eq_of_ne (fun h => hjk (Sum.inr_injective h)), sub_zero]
      exact h2 j hj
  · have hs : ∑ j, (oneE (Sum.inr k) : Gam n d) (Sum.inr j) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [oneE]
      · intro b _ hb
        simp only [oneE]
        exact Pi.single_eq_of_ne (fun h => hb (Sum.inr_injective h)) _
      · intro h
        exact absurd (Finset.mem_univ k) h
    show 0 ≤ ∑ j, (g - oneE (Sum.inr k) : Gam n d) (Sum.inr j)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [hs]
    have ht' : 1 ≤ ∑ j, g (Sum.inr j) := ht
    omega
end GlobalTheory.CompanionTheory.SurjectionOntoH4
