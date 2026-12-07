-- Prove2me | solution 1 for RSBDDHardness.PolyGap.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:23:37.246669+00:00
-- url     : https://prove2.me/submissions/c1bd955a-1e59-49ac-98c3-14f8c895e62f

import Mathlib
import Definitions.hex_37.hex_40.Def_RSBDDHardness_PolyGap_Algebra
open scoped BigOperators
open Classical

namespace RSBDDHardness.PolyGap.Prop35

open OneInThree

lemma natCast_eq_one {q : ℕ} (hq3 : 3 ≤ q) {n : ℕ} (hn : n ≤ 3) (h : (n : ZMod q) = 1) :
    n = 1 := by
  have h' : ((n : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rcases Nat.lt_or_ge 3 q with hq | hq
  · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  · have : q = 3 := by omega
    subst this
    interval_cases n <;> simp_all

lemma sum_apply_left (φ : OneInThree) (q : ℕ) (I : Finset (Fin φ.m × Bool)) (i : Fin φ.m) :
    (∑ p ∈ I, φ.vec q p.1 p.2) (Fin.castAdd φ.c i) =
      (((if (i, false) ∈ I then 1 else 0) + (if (i, true) ∈ I then 1 else 0) : ℕ) : ZMod q) := by
  rw [Finset.sum_apply]
  conv_lhs => rw [show I = Finset.univ.filter (· ∈ I) by simp, Finset.sum_filter,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, vec, Fin.append_left]
  rw [Finset.sum_eq_single i]
  · split_ifs <;> simp_all [one_add_one_eq_two]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma sum_apply_right (φ : OneInThree) (q : ℕ) (hφ : φ.DistinctClauses) (b : Fin φ.m → Bool)
    (r : Fin φ.c) :
    (∑ p ∈ Finset.univ.image (fun i => (i, b i)), φ.vec q p.1 p.2) (Fin.natAdd φ.m r) =
      (((Finset.univ.filter fun k : Fin 3 => b (φ.clause r k) = true).card : ℕ) : ZMod q) := by
  rw [Finset.sum_apply, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  simp only [vec, Fin.append_right, chi]
  rw [Finset.sum_boole]
  congr 1
  rw [← Finset.card_image_of_injective _ (hφ r)]
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  unfold Occurs
  constructor
  · rintro ⟨hb, k, hk⟩
    exact ⟨k, hk ▸ hb, hk⟩
  · rintro ⟨k, hb, hk⟩
    exact ⟨hk ▸ hb, k, hk⟩

lemma key (φ : OneInThree) (q : ℕ) (hq3 : 3 ≤ q) (hφ : φ.DistinctClauses)
    (I : Finset (Fin φ.m × Bool)) :
    (∑ p ∈ I, φ.vec q p.1 p.2) = φ.target q ↔
      ∃ b : Fin φ.m → Bool, I = Finset.univ.image (fun i => (i, b i)) ∧ φ.ExactSat b := by
  constructor
  · intro h
    have hcount : ∀ i, ((i, false) ∈ I ∧ (i, true) ∉ I) ∨ ((i, false) ∉ I ∧ (i, true) ∈ I) := by
      intro i
      have h0 := congrFun h (Fin.castAdd φ.c i)
      rw [sum_apply_left] at h0
      have h1 := natCast_eq_one hq3 (by split_ifs <;> simp) h0
      by_cases a : (i, false) ∈ I <;> by_cases c : (i, true) ∈ I <;> simp_all
    have hI : I = Finset.univ.image (fun i => (i, decide ((i, true) ∈ I))) := by
      ext ⟨i, c⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · intro hm
        exact ⟨i, rfl, by cases c <;> rcases hcount i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
      · rintro ⟨a, rfl, rfl⟩
        rcases hcount a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    refine ⟨_, hI, fun r => ?_⟩
    have h0 := congrFun h (Fin.natAdd φ.m r)
    rw [hI, sum_apply_right _ _ hφ] at h0
    exact natCast_eq_one hq3 ((Finset.card_le_univ _).trans (by simp)) h0
  · rintro ⟨b, rfl, hb⟩
    funext x
    refine Fin.addCases (fun i => ?_) (fun r => ?_) x
    · rw [sum_apply_left]
      cases hbi : b i <;> simp [target, hbi]
    · rw [sum_apply_right _ _ hφ, hb r]
      simp [target]

end RSBDDHardness.PolyGap.Prop35

open RSBDDHardness.PolyGap in
theorem solution (φ : OneInThree) (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hφ : φ.DistinctClauses) (I : Finset (Fin φ.m × Bool)) :
    ((∑ p ∈ I, φ.vec q p.1 p.2) = φ.target q ↔
        ∃ b : Fin φ.m → Bool, I = Finset.univ.image (fun i => (i, b i)) ∧ φ.ExactSat b) ∧
      ((∑ p ∈ I, φ.vec q p.1 p.2) = φ.target q → I.card = φ.m) := by
  refine ⟨Prop35.key φ q hq3 hφ I, fun h => ?_⟩
  obtain ⟨b, rfl, -⟩ := (Prop35.key φ q hq3 hφ I).mp h
  rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1)]
  simp
