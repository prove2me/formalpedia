-- Prove2me | solution 1 for AugmentedRank.symbMem_imp_powMem_of_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.805094+00:00
-- url     : https://prove2.me/submissions/340583ff-f82c-4e41-8635-4e05c17c9e46

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma PowMem.mono {t : ℕ} {a b : Fin n → ℕ} (h : PowMem E t a) (hab : a ≤ b) : PowMem E t b := by
  obtain ⟨P, hP, hc, hs⟩ := h
  exact ⟨P, hP, hc, hs.trans hab⟩

lemma powMem_one {e : Finset (Fin n)} (he : e ∈ E) : PowMem E 1 (ind e) :=
  ⟨{e}, by simpa using he, by simp, by simp⟩

lemma SymbMem.of_le {s t : ℕ} {a : Fin n → ℕ} (h : SymbMem E t a) (hst : s ≤ t) :
    SymbMem E s a := fun C hC => hst.trans (h C hC)

end AugmentedRank
end

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution
    (hom : ∀ (a : Fin n → ℕ) (m N : ℕ), 0 < N → PowMem E m a → PowMem E (N * m + 1) (N • a) →
      PowMem E (m + 1) a) :
    ∀ (a : Fin n → ℕ) (k : ℕ), SymbMem E k a → PowMem E k a := by
  classical
  intro a
  induction hs : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | _ s IH =>
  intro k
  induction k with
  | zero => intro _; exact powMem_zero a
  | succ j ihk =>
  intro hk
  have hj : PowMem E j a := ihk (hk.of_le (Nat.le_succ j))
  by_contra hne
  by_cases hA : ∃ i, 0 < a i ∧ ¬ PowMem E j (a - (Pi.single i 1 : Fin n → ℕ))
  · obtain ⟨i, hai, hni⟩ := hA
    have hlt : ∑ x, (a - (Pi.single i 1 : Fin n → ℕ)) x < s := by
      have hle : a - (Pi.single i 1 : Fin n → ℕ) ≤ a := tsub_le_self
      have : ∑ x, (a - (Pi.single i 1 : Fin n → ℕ)) x < ∑ x, a x := by
        apply Finset.sum_lt_sum (fun x _ => hle x)
        exact ⟨i, mem_univ _, by simp; omega⟩
      omega
    have hns : ¬ SymbMem E j (a - (Pi.single i 1 : Fin n → ℕ)) := fun h => hni (IH _ hlt _ rfl j h)
    simp only [SymbMem, not_forall, not_le] at hns
    obtain ⟨C, hC, hlt'⟩ := hns
    have h1 := hk C hC
    have h2 : ∑ x ∈ C, a x ≤ ∑ x ∈ C, (a - (Pi.single i 1 : Fin n → ℕ)) x + 1 := by
      have : ∑ x ∈ C, a x ≤ ∑ x ∈ C, ((a - (Pi.single i 1 : Fin n → ℕ)) x + (Pi.single i 1 : Fin n → ℕ) x) :=
        sum_le_sum fun x _ => by simp only [Pi.sub_apply]; omega
      rw [sum_add_distrib] at this
      refine this.trans (Nat.add_le_add_left ?_ _)
      rw [Finset.sum_pi_single']; split_ifs <;> simp
    omega
  · push Not at hA
    set S := univ.filter (fun i => 0 < a i) with hS
    by_cases hC : IsCover E (univ.filter fun i => a i = 0)
    · have := hk _ hC
      rw [sum_eq_zero (fun i hi => (mem_filter.1 hi).2)] at this
      omega
    · simp only [IsCover, not_forall, not_exists, not_and, mem_filter, mem_univ, true_and] at hC
      obtain ⟨e, heE, he⟩ := hC
      have heS : ∀ i ∈ e, 0 < a i := fun i hi => Nat.pos_of_ne_zero (he i hi)
      -- the sum of the packings
      have hsum : PowMem E (∑ i ∈ S, j) (∑ i ∈ S, (a - (Pi.single i 1 : Fin n → ℕ))) :=
        PowMem.sum S _ _ fun i hi => hA i (mem_filter.1 hi).2
      have htot := hsum.add (powMem_one heE)
      have hvec : ∑ i ∈ S, (a - (Pi.single i 1 : Fin n → ℕ)) + ind e ≤ S.card • a := by
        intro x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hx : ∑ i ∈ S, (a x - (Pi.single i 1 : Fin n → ℕ) x) + ∑ i ∈ S,
            (Pi.single i 1 : Fin n → ℕ) x = S.card * a x := by
          rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
          refine sum_congr rfl fun i hi => ?_
          have := (mem_filter.1 hi).2
          by_cases hix : x = i
          · subst hix; simp; omega
          · simp [hix]
        have hind : ind e x ≤ ∑ i ∈ S, (Pi.single i 1 : Fin n → ℕ) x := by
          have : ∑ i ∈ S, (Pi.single i 1 : Fin n → ℕ) x = if x ∈ S then 1 else 0 := by
            rw [show (fun i => (Pi.single i 1 : Fin n → ℕ) x) = fun i => (Pi.single x 1 :
              Fin n → ℕ) i from funext fun i => by simp [Pi.single_apply, eq_comm]]
            exact Finset.sum_pi_single' x 1 S
          rw [this]
          unfold ind
          split_ifs with h1 h2 <;> simp_all
        omega
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · -- `S = ∅`, so `e = ∅` and `x^a ∈ I^{j+1}` directly
        have he0 : e = ∅ := by
          rw [Finset.card_eq_zero] at h0
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi
          have : i ∈ S := mem_filter.2 ⟨mem_univ _, heS i hi⟩
          simp [h0] at this
        apply hne
        have := hj.add (powMem_one heE)
        have h0' : ind (∅ : Finset (Fin n)) = 0 := funext fun _ => by simp [ind]
        rwa [he0, h0', add_zero] at this
      · apply hne
        refine hom a j S.card hpos hj ?_
        rw [sum_const, smul_eq_mul] at htot
        exact htot.mono hvec
