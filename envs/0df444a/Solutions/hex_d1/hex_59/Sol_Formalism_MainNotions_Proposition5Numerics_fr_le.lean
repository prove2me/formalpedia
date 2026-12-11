-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.fr_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:22:23.367497+00:00
-- url     : https://prove2.me/submissions/b6f332ee-d3e4-4c55-89f8-9461b438ad31

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} {nL : ZMod J → ℕ}
theorem solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < nL j + r) (j' : ZMod J) (m : Fin r) :
    (j' = j ∧ Fr.fr (segZ j') (r - 1 - m.val) ≤ posU Fr (nL j) (segZ j) u) ↔ j' = j ∧ nL j + (r - 1 - m.val) ≤ u := by
  obtain ⟨-, -, hmono, -, -, -, -, -, -⟩ := hV
  have hsm : ∀ i k : ℕ, i < k → k < r → Fr.fr (segZ j) i < Fr.fr (segZ j) k := by
    intro i k hik hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
      · exact (ih h (by omega)).trans (hmono _ k (by omega))
      · subst h; exact hmono _ _ hk
  have hle : ∀ i k : ℕ, i < r → k < r → (Fr.fr (segZ j) i ≤ Fr.fr (segZ j) k ↔ i ≤ k) := by
    intro i k hi hk
    constructor
    · intro h; by_contra hc; exact absurd h (not_le.mpr (hsm k i (by omega) hi))
    · intro h; rcases h.lt_or_eq with h | h
      · exact (hsm _ _ h hk).le
      · rw [h]
  simp only [and_congr_right_iff]
  intro hj; rw [hj]
  have hm : r - 1 - m.val < r := by omega
  by_cases hu' : u < nL j
  · have hlt : llPos Fr (segZ j) u < Fr.fr (segZ j) 0 := by
      have hc : u < ((Fr.LLset (segZ j)).sort (· ≤ ·)).length := by
        rw [Finset.length_sort]; rw [← hnL]; exact hu'
      have hmem : llPos Fr (segZ j) u ∈ Fr.LLset (segZ j) := by
        unfold llPos
        rw [List.getD_eq_getElem _ _ hc]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hc)
      unfold Frames.LLset at hmem
      exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hmem).1).2
    have h0 : Fr.fr (segZ j) 0 ≤ Fr.fr (segZ j) (r - 1 - m.val) := (hle 0 _ (by omega) hm).mpr (Nat.zero_le _)
    unfold posU; rw [if_pos hu']
    constructor
    · intro h; exact absurd (lt_of_lt_of_le hlt h0) (not_lt.mpr h)
    · intro h; omega
  · unfold posU; rw [if_neg hu']
    rw [hle _ _ hm (by omega)]
    omega
