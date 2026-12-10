-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.wordLoss_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:37:45.172433+00:00
-- url     : https://prove2.me/submissions/462bca70-5037-4d24-ac41-91cd15a8098c

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {Fr} {L₁ N₁ : ℕ}
theorem listSum_fst_aux {k : ℕ} (g : Fin n' → ℝ) (l : List (Fin n' × (Fin k × Fin k))) :
    (l.map fun z => g z.1).sum = ∑ s : Fin n', ((l.filter fun z => z.1 = s).length : ℝ) * g s := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have : ∀ s : Fin n', (((z :: l).filter fun z => z.1 = s).length : ℝ) * g s =
        ((l.filter fun z => z.1 = s).length : ℝ) * g s + (if z.1 = s then g s else 0) := by
      intro s
      rw [List.filter_cons]
      by_cases h : z.1 = s
      · simp [h]; ring
      · simp [h]
    rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [add_comm]

theorem solution {k : ℕ} (l : List (Fin n' × (Fin k × Fin k))) (c0 : ℕ)
    (hc : ∀ s, (l.filter fun z => z.1 = s).length ≤ c0) (jz : ℤ) (u : ℕ) :
    wordLoss Fr l jz u ≤ 2 * ((Fr.letters jz).card : ℝ) * c0 := by
  unfold wordLoss
  rw [listSum_fst_aux (fun s => opCost Fr s jz u) l]
  set S := (Fr.letters jz).image (posOf n')
  have hop : ∀ s, opCost Fr s jz u ≤ if s ∈ S then 2 else 0 := by
    intro s
    unfold opCost
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; apply h2
      obtain ⟨x, hx, hxs, -⟩ := h1
      exact Finset.mem_image.2 ⟨x, hx, hxs⟩
    · norm_num
    · exact le_refl _
  have hnn : ∀ s, 0 ≤ opCost Fr s jz u := by
    intro s; unfold opCost; split_ifs <;> norm_num
  calc ∑ s : Fin n', ((l.filter fun z => z.1 = s).length : ℝ) * opCost Fr s jz u
      ≤ ∑ s : Fin n', (c0 : ℝ) * (if s ∈ S then 2 else 0) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul (by exact_mod_cast hc s) (hop s) (hnn s) (by positivity)
    _ = (c0 : ℝ) * (2 * (S.card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (c0 : ℝ) * (2 * ((Fr.letters jz).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : S.card ≤ (Fr.letters jz).card := Finset.card_image_le
        have : (S.card : ℝ) ≤ (Fr.letters jz).card := by exact_mod_cast this
        linarith
    _ = 2 * ((Fr.letters jz).card : ℝ) * c0 := by ring
