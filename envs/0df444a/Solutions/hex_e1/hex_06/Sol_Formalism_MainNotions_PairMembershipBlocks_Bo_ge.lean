-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Bo_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:39:39.40635+00:00
-- url     : https://prove2.me/submissions/309d68f7-e957-451f-91c6-87821a92ea06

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
theorem frMono_aux (hV : Fr.Valid L₁ N₁) (j : ℤ) : ∀ i, i < r → Fr.fr j 0 ≤ Fr.fr j i := by
  intro i
  induction i with
  | zero => intro _; exact le_refl _
  | succ k ih =>
    intro hk
    exact le_trans (ih (by omega)) (le_of_lt (hV.2.2.1 j k hk))

theorem oldest_mem_aux (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j x : ℤ) (hW : ¬ Fr.IsW j x) :
    Fr.oldest j x ∈ Fr.letters j := by
  unfold Frames.IsW at hW
  have m1 := frMono_aux hV (j - 1) (r - 1) (by omega)
  have m2 := frMono_aux hV j (r - 1) (by omega)
  have m4 : Fr.fr (j - 1) (r - 1) < Fr.fr j 0 := by
    have := hV.2.2.2.1 (j - 1); simpa using this
  have hTE := hV.2.2.2.2.1 (j - 1) (r - 1) (by omega)
  have hin : Fr.fr (j - 1) (r - 1) ∈ (Fr.letters j).filter (fun z => Even z ∧ z < x) := by
    rw [Finset.mem_filter]
    refine ⟨?_, hTE.2, by linarith⟩
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨m1, by linarith⟩, hTE.1⟩
  have hpos : 0 < ((Fr.letters j).filter (fun z => Even z ∧ z < x)).card :=
    Finset.card_pos.2 ⟨_, hin⟩
  unfold Frames.oldest
  simp only
  set L := ((Fr.letters j).filter (fun z => Even z ∧ z < x)).sort (· ≤ ·) with hL
  have hlen : L.length = ((Fr.letters j).filter (fun z => Even z ∧ z < x)).card := by
    rw [hL, Finset.length_sort]
  have hl' : L.length - r < L.length := by omega
  rw [List.getD_eq_getElem _ _ hl']
  have := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hl')
  exact (Finset.mem_filter.1 this).1

theorem solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (p : ℕ) (hp : 1 ≤ p) (deg : Fin n' → ℕ) (a : ℝ)
    (hdeg : ∀ s ∈ Fr.TT, a ≤ (deg s : ℝ)) (G : ℕ) (j x : ℤ) (hG : Fr.fr j (r - 1) - Fr.fr (j - 1) 0 ≤ G)
    (hx : x ∈ Fr.letters j) (hW : ¬ Fr.IsW j x) :
    a / (p : ℝ) ^ G ≤ Bo p Fr deg j x := by
  have ho := oldest_mem_aux hV hr j x hW
  set o := Fr.oldest j x with hodef
  unfold Frames.letters at ho
  rw [Finset.mem_filter, Finset.mem_Icc] at ho
  obtain ⟨⟨o1, o2⟩, oT⟩ := ho
  have hd : Fr.dist j o ≤ G := by
    unfold Frames.dist
    have : Fr.fr j (r - 1) - o ≤ (G : ℤ) := by linarith
    omega
  unfold Bo levDeg
  rw [← hodef]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpd : (0 : ℝ) < (p : ℝ) ^ Fr.dist j o := by positivity
  have hpG : (0 : ℝ) < (p : ℝ) ^ G := by positivity
  have hle : (p : ℝ) ^ Fr.dist j o ≤ (p : ℝ) ^ G := pow_le_pow_right₀ hp' hd
  have ha := hdeg _ oT
  rcases le_or_gt a 0 with h0 | h0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg h0 hpG.le) (div_nonneg (by positivity) hpd.le)
  · calc a / (p : ℝ) ^ G ≤ a / (p : ℝ) ^ Fr.dist j o := div_le_div_of_nonneg_left h0.le hpd hle
      _ ≤ _ := div_le_div_of_nonneg_right ha hpd.le
