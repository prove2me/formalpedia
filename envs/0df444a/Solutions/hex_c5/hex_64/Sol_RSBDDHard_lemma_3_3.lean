-- Prove2me | solution 1 for RSBDDHard.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:29:34.724781+00:00
-- url     : https://prove2.me/submissions/e7e58ae9-4047-4a02-ac15-99a18ec35ed5

import Mathlib
import Definitions.hex_87.hex_b7.Def_RSBDDHard_recipProd

set_option autoImplicit false

open Polynomial RSBDDHard

theorem w14_RSBDDHard_lemma_3_3_key (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (lam : F) :
    (∏ a : ZMod p, (1 - C (lam + algebraMap (ZMod p) F a) * X) : F[X]) =
      1 - X ^ (p - 1) - C (lam ^ p - lam) * X ^ p := by
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hXp : (X : F[X]) ^ (p - 1) * X = X ^ p := pow_sub_one_mul hp.ne_zero _
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  set φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F) with hφ
  set ψ : ZMod p →+* RatFunc F := φ.comp (C.comp (algebraMap (ZMod p) F)) with hψ
  have hz : φ X ≠ 0 := by
    intro h
    exact X_ne_zero (hinj (by rw [h, map_zero]))
  have base : ∀ y : RatFunc F, ∏ a : ZMod p, (y - ψ a) = y ^ p - y := by
    intro y
    have h0 : (∏ a : ZMod p, (X - C a) : (ZMod p)[X]) = X ^ p - X := by
      have hm : (X ^ p - X : (ZMod p)[X]).Monic :=
        monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
      have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rw [ZMod.card] at hr
      have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
        rw [hr, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]; simp)
      rw [hr] at this
      simpa using this
    have h := congrArg (eval₂ ψ y) h0
    simpa [eval₂_finsetProd, ZMod.card] using h
  have hrhs : (1 - X ^ (p - 1) - C (lam ^ p - lam) * X ^ p : F[X]) =
      (1 - C lam * X) ^ p - X ^ (p - 1) * (1 - C lam * X) := by
    have hX2 : (X : F[X]) ^ (p - 1) * (C lam * X) = C lam * X ^ p := by rw [← hXp]; ring
    rw [sub_pow_char, mul_sub, hX2]
    simp only [one_pow, mul_pow, C_sub, C_pow]
    ring
  rw [hrhs]
  apply hinj
  set y : RatFunc F := (1 - φ (C lam) * φ X) / φ X with hy
  have hzy : φ X * y = 1 - φ (C lam) * φ X := by rw [hy]; field_simp
  have hterm : ∀ a : ZMod p, φ (1 - C (lam + algebraMap (ZMod p) F a) * X) = φ X * (y - ψ a) := by
    intro a
    rw [mul_sub, hzy]
    simp only [hψ, map_sub, map_one, map_mul, map_add, RingHom.comp_apply]
    ring
  change φ _ = φ _
  rw [map_prod]
  simp only [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, base, mul_sub,
    ← mul_pow, hzy]
  have : φ X ^ p * y = φ X ^ (p - 1) * (φ X * y) := by
    rw [← mul_assoc, pow_sub_one_mul hp.ne_zero]
  rw [this, hzy]
  simp only [map_sub, map_one, map_mul, map_pow]

theorem w14_RSBDDHard_lemma_3_3_part1 {F : Type*} [Field F] (p : ℕ) (hp : 3 ≤ p)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → F) :
    (X : F[X]) ^ (p + 1) ∣ (∏ i ∈ s, (1 - X ^ (p - 1) - C (b i) * X ^ p)) -
      (1 - (s.card : F[X]) * X ^ (p - 1) - C (∑ i ∈ s, b i) * X ^ p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have e1 : 3 + k - 1 = k + 2 := by omega
  rw [e1]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨R, hR⟩ := ih
    rw [sub_eq_iff_eq_add] at hR
    rw [hR]
    refine ⟨(1 - X ^ (k + 2) - C (b a) * X ^ (3 + k)) * R + X ^ k * ((s.card : F[X]) +
      C (∑ i ∈ s, b i) * X + C (b a) * (s.card : F[X]) * X +
      C (b a) * C (∑ i ∈ s, b i) * X ^ 2), ?_⟩
    simp only [C_add, Nat.cast_add, Nat.cast_one]
    ring

theorem w14_RSBDDHard_lemma_3_3_part2 {F : Type*} [Field F] (p : ℕ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → F) :
    (X : F[X]) ^ (2 * p) ∣ (∏ i ∈ s, (1 - X ^ (p - 1) - C (b i) * X ^ p)) -
      ((1 - X ^ (p - 1)) ^ s.card -
        C (∑ i ∈ s, b i) * X ^ p * (1 - X ^ (p - 1)) ^ (s.card - 1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨R, hR⟩ := ih
    rw [sub_eq_iff_eq_add] at hR
    rw [hR, Nat.add_sub_cancel]
    rcases Finset.eq_empty_or_nonempty s with rfl | hne
    · refine ⟨(1 - X ^ (p - 1) - C (b a) * X ^ p) * R, ?_⟩
      simp
      ring
    · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by
        have := Finset.card_pos.mpr hne; omega⟩
      rw [hm, Nat.add_sub_cancel]
      refine ⟨(1 - X ^ (p - 1) - C (b a) * X ^ p) * R +
        C (b a) * C (∑ i ∈ s, b i) * (1 - X ^ (p - 1)) ^ m, ?_⟩
      simp only [C_add]
      ring

theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) {F : Type*} [Field F]
    [Algebra (ZMod p) F] (w : ℕ) (l : Fin w → F) :
    (X ^ (p + 1) ∣ (∏ i, ∏ a : ZMod p, (1 - C (l i + algebraMap (ZMod p) F a) * X)) -
      (1 - (w : F[X]) * X ^ (p - 1) - C (artinSchreier p (∑ i, l i)) * X ^ p)) ∧
    (∀ d : ℕ, 1 ≤ w → d < 2 * p →
      X ^ (d + 1) ∣ (∏ i, ∏ a : ZMod p, (1 - C (l i + algebraMap (ZMod p) F a) * X)) -
        ((1 - X ^ (p - 1)) ^ w -
          C (artinSchreier p (∑ i, l i)) * X ^ p * (1 - X ^ (p - 1)) ^ (w - 1))) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hL : artinSchreier p (∑ i, l i) = ∑ i, (l i ^ p - l i) := by
    rw [artinSchreier, sum_pow_char, Finset.sum_sub_distrib]
  simp only [w14_RSBDDHard_lemma_3_3_key, hL]
  constructor
  · have h := w14_RSBDDHard_lemma_3_3_part1 (F := F) p (by omega) Finset.univ
      (fun i : Fin w => l i ^ p - l i)
    simpa using h
  · intro d _ hd
    have h := w14_RSBDDHard_lemma_3_3_part2 (F := F) p Finset.univ
      (fun i : Fin w => l i ^ p - l i)
    refine (pow_dvd_pow X (show d + 1 ≤ 2 * p by omega)).trans ?_
    simpa using h
