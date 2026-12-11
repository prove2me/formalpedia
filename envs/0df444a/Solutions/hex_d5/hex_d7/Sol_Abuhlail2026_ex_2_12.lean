-- Prove2me | solution 1 for Abuhlail2026.ex_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:15:21.198497+00:00
-- url     : https://prove2.me/submissions/7fb06194-8f34-400c-a9cb-d5bc3f123ae8

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane168Abu

open Abuhlail2026

variable (p : ℕ) [Fact p.Prime]

theorem ideal_eq (A : Set (ZMod p)) (hA : (zeroMulZMod p).IsIdeal A) :
    A = {0} ∨ A = Set.univ := by
  haveI : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  obtain ⟨hne, hadd, hmul⟩ := hA
  obtain ⟨a0, ha0⟩ := hne
  have h0 : (0 : ZMod p) ∈ A := (hmul 0 a0 ha0).1
  by_cases hsub : ∀ a ∈ A, a = 0
  · left
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx; exact hsub x hx
    · intro hx; rw [hx]; exact h0
  · right
    push_neg at hsub
    obtain ⟨a, ha, ha0'⟩ := hsub
    have hnsmul : ∀ n : ℕ, n • a ∈ A := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ k ih =>
        rw [succ_nsmul]
        exact hadd _ ih _ ha
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (x * a⁻¹)
    have hxa : x = n • a := by
      have ha_ne : a ≠ 0 := ha0'
      rw [nsmul_eq_mul, hn]
      field_simp
    rw [hxa]
    exact hnsmul n

theorem ideal_singleton_zero : (zeroMulZMod p).IsIdeal ({0} : Set (ZMod p)) := by
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb ⊢
    rw [ha, hb]
    show (0 : ZMod p) + 0 = 0
    simp
  · intro s a ha
    constructor <;> rfl

theorem ideal_univ : (zeroMulZMod p).IsIdeal (Set.univ : Set (ZMod p)) := by
  refine ⟨⟨0, trivial⟩, ?_, ?_⟩
  · intro a _ b _
    trivial
  · intro s a _
    constructor <;> trivial

theorem prod_univ_subset_singleton :
    (zeroMulZMod p).prod Set.univ Set.univ ⊆ ({0} : Set (ZMod p)) := by
  intro z hz
  induction hz with
  | mul _ _ => rfl
  | add _ _ ih1 ih2 =>
    simp only [Set.mem_singleton_iff] at ih1 ih2 ⊢
    rw [ih1, ih2]
    show (0 : ZMod p) + 0 = 0
    simp

theorem singleton_ne_univ : ({0} : Set (ZMod p)) ≠ Set.univ := by
  intro h
  have h1 : (1 : ZMod p) ∈ ({0} : Set (ZMod p)) := by rw [h]; trivial
  simp only [Set.mem_singleton_iff] at h1
  exact one_ne_zero h1

theorem ex_2_12 :
    (zeroMulZMod p).IsCommutative ∧
      (∀ m, (zeroMulZMod p).IsMaximal m ↔ m = {0}) ∧ (zeroMulZMod p).IsKMaximal {0} ∧
      ¬ (zeroMulZMod p).IsPrime {0} ∧ ¬ (zeroMulZMod p).IsSemiprime {0} ∧
      ¬ (zeroMulZMod p).HasLocalUnits := by
  haveI : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rfl
  · intro m
    constructor
    · intro hm
      rcases ideal_eq p m hm.1 with h | h
      · exact h
      · exact absurd h hm.2.1
    · intro hm
      rw [hm]
      refine ⟨ideal_singleton_zero p, singleton_ne_univ p, ?_⟩
      intro K hK _
      exact ideal_eq p K hK
  · have hsub0 : (zeroMulZMod p).IsSubtractive ({0} : Set (ZMod p)) := by
      refine ⟨⟨0, rfl⟩, ?_⟩
      rintro s ⟨a, ha, a', ha', hs⟩
      simp only [Set.mem_singleton_iff] at ha ha'
      rw [ha, ha'] at hs
      simp only [Set.mem_singleton_iff]
      have hs' : s + 0 = 0 := hs
      simpa using hs'
    refine ⟨⟨ideal_singleton_zero p, hsub0⟩, singleton_ne_univ p, ?_⟩
    intro K hK _
    exact ideal_eq p K hK.1
  · intro h
    have hprod : (zeroMulZMod p).prod Set.univ Set.univ ⊆ ({0} : Set (ZMod p)) :=
      prod_univ_subset_singleton p
    rcases h.2.2 Set.univ Set.univ (ideal_univ p) (ideal_univ p) hprod with hsub | hsub
    · have h1 := hsub (Set.mem_univ 1)
      simp only [Set.mem_singleton_iff] at h1
      exact one_ne_zero h1
    · have h1 := hsub (Set.mem_univ 1)
      simp only [Set.mem_singleton_iff] at h1
      exact one_ne_zero h1
  · intro h
    have hprod : (zeroMulZMod p).prod Set.univ Set.univ ⊆ ({0} : Set (ZMod p)) :=
      prod_univ_subset_singleton p
    have hsub := h.2.2 Set.univ (ideal_univ p) hprod
    have h1 := hsub (Set.mem_univ 1)
    simp only [Set.mem_singleton_iff] at h1
    exact one_ne_zero h1
  · intro h
    obtain ⟨e, -, he⟩ := h {1} ⟨1, by simp⟩
    obtain ⟨h1, -⟩ := he 1 (by simp)
    have hz : (0 : ZMod p) = 1 := h1
    exact zero_ne_one hz

end Lane168Abu

theorem solution (p : ℕ) [Fact p.Prime] :
    (Abuhlail2026.zeroMulZMod p).IsCommutative ∧
      (∀ m, (Abuhlail2026.zeroMulZMod p).IsMaximal m ↔ m = {0}) ∧
        (Abuhlail2026.zeroMulZMod p).IsKMaximal {0} ∧
      ¬ (Abuhlail2026.zeroMulZMod p).IsPrime {0} ∧
        ¬ (Abuhlail2026.zeroMulZMod p).IsSemiprime {0} ∧
        ¬ (Abuhlail2026.zeroMulZMod p).HasLocalUnits :=
  Lane168Abu.ex_2_12 p

