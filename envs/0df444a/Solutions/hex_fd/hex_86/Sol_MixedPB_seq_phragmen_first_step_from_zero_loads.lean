-- Prove2me | solution 1 for MixedPB.seq_phragmen_first_step_from_zero_loads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:32:08.993697+00:00
-- url     : https://prove2.me/submissions/e12e6612-4f16-4949-9127-912af56f2f24

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragFirstAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma earned_zero (I : Instance n P) (q : P) (s : ℝ) (hs : 0 ≤ s) :
    phragmenEarned I (fun _ => 0) q s = (supporters I q).card * s := by
  unfold phragmenEarned
  simp only [sub_zero, max_eq_right hs, Finset.sum_const, nsmul_eq_mul]

lemma earned_zero_nonpos (I : Instance n P) (q : P) (s : ℝ) (hs : s ≤ 0) :
    phragmenEarned I (fun _ => 0) q s = 0 := by
  unfold phragmenEarned
  simp only [sub_zero, max_eq_left hs, Finset.sum_const_zero]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  have hne : (supporters I q).Nonempty := by simpa [supporters] using I.support_nonempty q
  exact_mod_cast hne.card_pos

end PhragFirstAux

open PhragFirstAux in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (p : P) (t : ℝ)
    (ht : phragmenEarned I (fun _ => 0) p t = I.cost p)
    (hmin : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) :
    t = I.cost p / (supporters I p).card ∧
    ∀ q, AffordableAt I B S q → I.cost p / (supporters I p).card ≤ I.cost q / (supporters I q).card := by
  have hcp := I.cost_pos p
  have htpos : 0 < t := by
    by_contra hle
    rw [not_lt] at hle
    rw [earned_zero_nonpos I p t hle] at ht
    linarith
  rw [earned_zero I p t htpos.le] at ht
  have hteq : t = I.cost p / (supporters I p).card := by
    rw [eq_div_iff (card_pos I p).ne']; linarith
  refine ⟨hteq, fun q hq => ?_⟩
  rw [← hteq]
  by_contra hlt
  rw [not_le] at hlt
  have hs : 0 ≤ I.cost q / (supporters I q).card := (div_pos (I.cost_pos q) (card_pos I q)).le
  have := hmin q hq _ hlt
  rw [earned_zero I q _ hs, mul_div_cancel₀ _ (card_pos I q).ne'] at this
  exact lt_irrefl _ this
