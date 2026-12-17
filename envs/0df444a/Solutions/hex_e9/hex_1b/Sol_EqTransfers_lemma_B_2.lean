-- Prove2me | solution 1 for EqTransfers.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-17T06:13:33.59353+00:00
-- url     : https://prove2.me/submissions/51f67bf8-101a-4f6d-a9ea-22b6cb592304

import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
open scoped BigOperators
open Finset
open EqTransfers
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (hπ : AGT.IsMixedProfile π) (i : Fin N) (a : S i) :
    gradSW u π i a = ∑ j, AGT.expectedPayoff u (unilDev π i a) j := by
  classical
  let D : ∀ j, S j → ℝ := Pi.single i (Pi.single a (1 : ℝ))
  let line : ℝ → (∀ j, S j → ℝ) := fun t => π + t • D
  have hprob (t : ℝ) (s : ∀ j, S j) :
      AGT.profileProb (line t) s = AGT.profileProb π s + t * AGT.profileProb (unilDev π i a) s := by
    unfold AGT.profileProb
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul Finset.univ (fun j => π j (s j)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul Finset.univ (fun j => unilDev π i a j (s j)) (Finset.mem_univ i)]
    have hleft : (∏ j ∈ Finset.univ.erase i, line t j (s j)) =
        ∏ j ∈ Finset.univ.erase i, π j (s j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [line, D, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    have hright : (∏ j ∈ Finset.univ.erase i, unilDev π i a j (s j)) =
        ∏ j ∈ Finset.univ.erase i, π j (s j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [unilDev, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hleft, hright]
    have hpure : pureLottery a = Pi.single a (1 : ℝ) := by
      funext b
      by_cases h : b = a <;> simp [pureLottery, Pi.single_apply, h, eq_comm]
    simp [line, D, unilDev, hpure]
    ring
  have hpay (t : ℝ) (j : Fin N) :
      AGT.expectedPayoff u (line t) j =
        AGT.expectedPayoff u π j + t * AGT.expectedPayoff u (unilDev π i a) j := by
    unfold AGT.expectedPayoff
    simp_rw [hprob, add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have haff : (socialWelfare u ∘ line) = fun t => socialWelfare u π +
      t * socialWelfare u (unilDev π i a) := by
    funext t
    simp only [Function.comp_apply, socialWelfare, hpay, Finset.sum_add_distrib, Finset.mul_sum]
  have hd : DifferentiableAt ℝ (socialWelfare u) π := by
    unfold socialWelfare AGT.expectedPayoff AGT.profileProb
    fun_prop
  have dl : HasDerivAt line D 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add π)
  have d₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl (by simp [line])
  have d₂ : HasDerivAt (socialWelfare u ∘ line) (socialWelfare u (unilDev π i a)) 0 := by
    rw [haff]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (socialWelfare u (unilDev π i a))).const_add (socialWelfare u π))
  exact d₁.deriv.symm.trans d₂.deriv

