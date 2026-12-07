-- Prove2me | solution 1 for CyclotomicRankTwoSVP.Main.rs_squared_minimum
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:24:14.642554+00:00
-- url     : https://prove2.me/submissions/80c26dca-53d6-4c5b-8cbf-fa426350aac6

import Mathlib
import Definitions.hex_8e.hex_b2.Def_CyclotomicRankTwoSVP_Main_Arithmetic

open scoped BigOperators
open CyclotomicRankTwoSVP.Main

namespace CR2RSSquared

theorem esymm_eq_of_psum {R : Type*} [Field R] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (x : σ → R) (y : τ → R) (k : ℕ) (hk : ∀ j : ℕ, 0 < j → j < k → (j : R) ≠ 0)
    (hp : ∀ j, 0 < j → j < k → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ j, j < k → (Finset.univ.val.map x).esymm j = (Finset.univ.val.map y).esymm j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · have hx := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ R j)
      have hy := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum τ R j)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
        MvPolynomial.aeval_X] at hx hy
      have hrhs : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
            (-1 : R) ^ a.1 * (Finset.univ.val.map x).esymm a.1 * ∑ i, x i ^ a.2 =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
            (-1 : R) ^ a.1 * (Finset.univ.val.map y).esymm a.1 * ∑ i, y i ^ a.2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega), hp a.2 (by omega) (by omega)]
      have h := hx.trans (hrhs ▸ hy.symm)
      exact mul_left_cancel₀ (hk j hj0 hj) h

theorem key (q k : ℕ) [Fact q.Prime] (hkq : 2 * k ≤ q) (hk : 1 ≤ k)
    (z : ZMod q → ℤ) (hz : syndrome k z = 0) (hsum : ∑ a, (z a).natAbs < 2 * k) : z = 0 := by
  classical
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  set P : ZMod q → ℕ := fun a => (z a).toNat with hPdef
  set M : ZMod q → ℕ := fun a => (-z a).toNat with hMdef
  have hzPM : ∀ a, z a = (P a : ℤ) - M a := by intro a; simp only [P, M]; omega
  have habs : ∀ a, (z a).natAbs = P a + M a := by intro a; simp only [P, M]; omega
  let x : (Σ a : ZMod q, Fin (P a)) → ZMod q := fun p => p.1
  let y : (Σ a : ZMod q, Fin (M a)) → ZMod q := fun p => p.1
  have hpow : ∀ j : ℕ, j < k → ∑ i, x i ^ j = ∑ i, y i ^ j := by
    intro j hj
    have h := congrFun hz ⟨j, hj⟩
    simp only [syndrome, Pi.zero_apply] at h
    simp only [x, y, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hzPM a]; push_cast; ring
  have hcx : Fintype.card (Σ a : ZMod q, Fin (P a)) = ∑ a, P a := by simp
  have hcy : Fintype.card (Σ a : ZMod q, Fin (M a)) = ∑ a, M a := by simp
  have hPM : ∑ a, P a + ∑ a, M a < 2 * k := by
    rw [← Finset.sum_add_distrib]; simpa [habs] using hsum
  have hcard : ∑ a, P a = ∑ a, M a := by
    have h0 := hpow 0 (by omega)
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcx,
      hcy] at h0
    rw [ZMod.natCast_eq_natCast_iff'] at h0
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
  have hes := esymm_eq_of_psum x y k
    (fun j hj0 hjk h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hj0 h) (by omega))
    (fun j _ hj => hpow j hj)
  have hpoly : ((Finset.univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, hcx, hcy, hcard]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hes j (by omega)]
  have hm : Finset.univ.val.map x = Finset.univ.val.map y := by
    have := congrArg Polynomial.roots hpoly
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  funext a
  by_contra hne
  simp only [Pi.zero_apply] at hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hMa : 0 < M a := by simp only [M]; omega
    have hmem : a ∈ Finset.univ.val.map y :=
      Multiset.mem_map.mpr ⟨⟨a, ⟨0, hMa⟩⟩, Finset.mem_univ _, rfl⟩
    rw [← hm, Multiset.mem_map] at hmem
    obtain ⟨⟨b, i⟩, _, hb⟩ := hmem
    simp only [x] at hb
    subst hb
    have := i.isLt
    simp only [P] at this
    omega
  · have hPa : 0 < P a := by simp only [P]; omega
    have hmem : a ∈ Finset.univ.val.map x :=
      Multiset.mem_map.mpr ⟨⟨a, ⟨0, hPa⟩⟩, Finset.mem_univ _, rfl⟩
    rw [hm, Multiset.mem_map] at hmem
    obtain ⟨⟨b, i⟩, _, hb⟩ := hmem
    simp only [y] at hb
    subst hb
    have := i.isLt
    simp only [M] at this
    omega

end CR2RSSquared

theorem solution (q k : ℕ) [Fact q.Prime] (hk : 1 ≤ k) (hkq : 2 * k ≤ q) :
    CyclotomicRankTwoSVP.Main.firstSquared CyclotomicRankTwoSVP.Main.coeffNorm
      (CyclotomicRankTwoSVP.Main.RSLattice q k : Set (ZMod q → ℤ)) ≥ 2 * k := by
  classical
  apply le_csInf
  · refine ⟨_, Pi.single 0 (q : ℤ), ?_, ?_, rfl⟩
    · show syndrome k _ = 0
      funext j
      simp [syndrome, Pi.single_apply]
    · intro h
      have := congrFun h 0
      simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_eq_zero] at this
      exact (Fact.out : q.Prime).ne_zero this
  · rintro t ⟨v, hv, hv0, rfl⟩
    by_contra hlt
    push Not at hlt
    apply hv0
    apply CR2RSSquared.key q k hkq hk v hv
    have hle : (∑ a, ((v a).natAbs : ℝ)) ≤ coeffNorm v := by
      unfold coeffNorm
      apply Finset.sum_le_sum
      intro a _
      have := Int.natAbs_le_self_sq (v a)
      rw [Nat.cast_natAbs]
      exact_mod_cast this
    exact_mod_cast (lt_of_le_of_lt hle hlt)
