-- Prove2me | solution 1 for AHU.Arith.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:51:04.223188+00:00
-- url     : https://prove2.me/submissions/8c5f77ff-fc9f-40fd-b478-a46423a12b06

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

theorem solution (k : ℕ) (p : Fin k → ℤ) (hpos : ∀ i, 0 < p i)
    (hcop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    Set.BijOn (fun (u : ℤ) (i : Fin k) => u % p i) (Set.Ico 0 (∏ i, p i))
      (Set.univ.pi fun i => Set.Ico 0 (p i)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    apply Set.mem_univ_pi.mpr
    intro i
    exact ⟨Int.emod_nonneg _ (ne_of_gt (hpos i)), Int.emod_lt_of_pos _ (hpos i)⟩
  · intro a ha b hb hab
    have hdiv : (∏ i, p i) ∣ b - a :=
      Fintype.prod_dvd_of_coprime hcop fun i =>
        Int.modEq_iff_dvd.mp (show a ≡ b [ZMOD p i] from congrFun hab i)
    have hmod := Int.modEq_iff_dvd.mpr hdiv
    change a % (∏ i, p i) = b % (∏ i, p i) at hmod
    simpa only [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] using hmod
  · intro f hf
    have hf' : ∀ i, 0 ≤ f i ∧ f i < p i := Set.mem_univ_pi.mp hf
    let q : Fin k → ℕ := fun i => (p i).natAbs
    let a : Fin k → ℕ := fun i => (f i).natAbs
    have hqcast (i : Fin k) : (q i : ℤ) = p i :=
      Int.natAbs_of_nonneg (le_of_lt (hpos i))
    have hacast (i : Fin k) : (a i : ℤ) = f i :=
      Int.natAbs_of_nonneg (hf' i).1
    have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), q i ≠ 0 := by
      intro i hi
      exact Int.natAbs_ne_zero.mpr (ne_of_gt (hpos i))
    have hqcop : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
        (fun i j => Nat.Coprime (q i) (q j)) := by
      intro i hi j hj hij
      exact Int.isCoprime_iff_nat_coprime.mp (hcop hij)
    let z := Nat.chineseRemainderOfFinset a q Finset.univ hq0 hqcop
    have hzlt : (z : ℕ) < ∏ i, q i :=
      Nat.chineseRemainderOfFinset_lt_prod a q hq0 hqcop
    have hprod : ((∏ i, q i : ℕ) : ℤ) = ∏ i, p i := by
      simp only [Nat.cast_prod, hqcast]
    refine ⟨((z : ℕ) : ℤ), ⟨Int.natCast_nonneg _, ?_⟩, ?_⟩
    · rw [← hprod]
      exact Int.ofNat_lt.mpr hzlt
    · funext i
      have hz : ((z : ℕ) : ℤ) ≡ (a i : ℤ) [ZMOD (q i : ℤ)] :=
        Int.natCast_modEq_iff.mpr (z.property i (Finset.mem_univ i))
      rw [hqcast, hacast] at hz
      change ((z : ℕ) : ℤ) % p i = f i % p i at hz
      simpa only [Int.emod_eq_of_lt (hf' i).1 (hf' i).2] using hz
