-- Prove2me | solution 1 for Nishibuchi2026.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T14:04:24.544606+00:00
-- url     : https://prove2.me/submissions/52c7f9e2-029c-4678-893f-8a0ee410634f

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

/-!
Standalone proof of `Nishibuchi2026.lemma1`:
For a Wall-Sun-Sun prime `p ≥ 7`, both alternating harmonic sums
`∑_{p/5 < k < p/3} (-1)^k / k` and `∑_{p/3 < k < 3p/5} (-1)^k / k` vanish in `ZMod p`.

Part I proves `S₁ = S₂` for every prime `p ≥ 7` via Lehmer's Fermat-quotient congruence
`m * q_m = - ∑_{j=1}^{m-1} H(j/m)` applied to `m ∈ {2, 3, 5, 6, 10}`.
Part II proves `S₁ + S₂ = 5 * (F_{p - (p/5)} / p)` in `ZMod p` via the 5-section
binomial recurrence `C(p, 4p) - C(p, 3p) = F_{p - (p/5)}`.
-/

private def H (p m j : ℕ) : ZMod p :=
  ∑ k ∈ (Ico 1 p).filter (fun k => m * k < j * p), (k : ZMod p)⁻¹

private def A (p num den : ℕ) : ZMod p :=
  ∑ k ∈ (Ico 1 p).filter (fun k => den * k < num * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)

private def fq (p m : ℕ) : ZMod p :=
  (((m ^ (p - 1) - 1) / p : ℕ) : ZMod p)

private lemma zmod_natCast_ne_zero_of_lt {p a : ℕ} [Fact p.Prime] (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha0 hap

private lemma sum_inv_Ico_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  have hsym : ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = - ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [mem_Ico] at hk1 hk2
      omega
    · intro b hb
      simp only [mem_Ico] at hb
      refine ⟨p - b, ?_, by omega⟩
      simp only [mem_Ico]; omega
    · intro k hk
      simp only [mem_Ico] at hk
      have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.2), ZMod.natCast_self, zero_sub]
      rw [hsub, inv_neg, neg_neg]
  have h2 : (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
    calc (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹
        = (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) + (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) := two_mul _
      _ = (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) + -(∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) := by nth_rw 2 [hsym]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left hp2

private lemma mul_ne_mul_p {p m j k : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hk0 : 0 < k) (hkp : k < p) :
    m * k ≠ j * p := by
  intro h
  have hdvd : p ∣ m * k := ⟨j, by linarith⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact hm h1
  · exact Nat.not_dvd_of_pos_of_lt hk0 hkp h2

private lemma sum_inv_gt_eq_neg_H {p m j : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : ¬ p ∣ m) :
    ∑ k ∈ (Ico 1 p).filter (fun k => j * p < m * k), (k : ZMod p)⁻¹ = - H p m j := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Ico 1 p)
    (p := fun k => m * k < j * p) (f := fun k => (k : ZMod p)⁻¹)
  rw [sum_inv_Ico_eq_zero hp3] at hpart
  have hfilt : (Ico 1 p).filter (fun k => ¬ m * k < j * p) =
      (Ico 1 p).filter (fun k => j * p < m * k) := by
    ext k
    simp only [mem_filter, mem_Ico, not_lt]
    constructor
    · rintro ⟨⟨hk1, hkp⟩, hge⟩
      refine ⟨⟨hk1, hkp⟩, lt_of_le_of_ne hge ?_⟩
      exact (mul_ne_mul_p Fact.out hm (by omega) hkp).symm
    · rintro ⟨hk, hlt⟩
      exact ⟨hk, le_of_lt hlt⟩
  rw [hfilt] at hpart
  unfold H
  exact eq_neg_of_add_eq_zero_right hpart

private lemma H_symm {p m j : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : ¬ p ∣ m) (hj : j ≤ m) :
    H p m (m - j) = H p m j := by
  have hgt := sum_inv_gt_eq_neg_H (p := p) (m := m) (j := j) hp3 hm
  have hbij : ∑ k ∈ (Ico 1 p).filter (fun k => j * p < m * k), (k : ZMod p)⁻¹ =
      - H p m (m - j) := by
    unfold H
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Ico] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : m * (p - k) + m * k = m * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hk.1.2)]
      have h2 : (m - j) * p + j * p = m * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj]
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [mem_filter, mem_Ico] at hk1 hk2
      omega
    · intro b hb
      simp only [mem_filter, mem_Ico] at hb
      refine ⟨p - b, ?_, by omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : m * (p - b) + m * b = m * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hb.1.2)]
      have h2 : (m - j) * p + j * p = m * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj]
      omega
    · intro k hk
      simp only [mem_filter, mem_Ico] at hk
      have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.1.2), ZMod.natCast_self, zero_sub]
      rw [hsub, inv_neg, neg_neg]
  have : - H p m (m - j) = - H p m j := hbij.symm.trans hgt
  exact neg_inj.mp this

private lemma H_scale {p m j c : ℕ} (hc : 0 < c) :
    H p (c * m) (c * j) = H p m j := by
  unfold H
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, ?_⟩
    have : c * (m * k) < c * (j * p) := by linarith
    exact lt_of_mul_lt_mul_left this (Nat.zero_le c)
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, ?_⟩
    have := Nat.mul_lt_mul_of_pos_left hlt hc
    linarith

private lemma fq_mul {p a b : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    fq p (a * b) = fq p a + fq p b := by
  have hp : p.Prime := Fact.out
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => ha (by simp [h]))
  have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun h => hb (by simp [h]))
  have ha1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha_pos
  have hb1 : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ hb_pos
  have hdvd_a : p ∣ a ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha1, Nat.cast_pow, Nat.cast_one]
    have haz : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one haz, sub_self]
  have hdvd_b : p ∣ b ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hb1, Nat.cast_pow, Nat.cast_one]
    have hbz : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one hbz, sub_self]
  set qa := (a ^ (p - 1) - 1) / p
  set qb := (b ^ (p - 1) - 1) / p
  have hqa : a ^ (p - 1) = 1 + p * qa := by
    have := Nat.mul_div_cancel' hdvd_a; dsimp [qa] at *; omega
  have hqb : b ^ (p - 1) = 1 + p * qb := by
    have := Nat.mul_div_cancel' hdvd_b; dsimp [qb] at *; omega
  have hmul : (a * b) ^ (p - 1) - 1 = p * (qa + qb + p * qa * qb) := by
    rw [mul_pow, hqa, hqb]
    have : (1 + p * qa) * (1 + p * qb) = 1 + p * (qa + qb + p * qa * qb) := by ring
    omega
  unfold fq
  rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
  push_cast
  rw [ZMod.natCast_self]
  ring

private lemma prod_add_mul_of_sq_zero {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (π : R) (hπ2 : π * π = 0) (s : Finset α) (c d : α → R) :
    ∏ x ∈ s, (c x + π * d x) = (∏ x ∈ s, c x) + π * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha]
    have herase_a : (insert a s).erase a = s := Finset.erase_insert ha
    have hsum_er : ∑ x ∈ s, d x * ∏ y ∈ (insert a s).erase x, c y =
        c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      have her : (insert a s).erase x = insert a (s.erase x) := Finset.erase_insert_of_ne hax
      rw [her, Finset.prod_insert (by simp [ha])]
      ring
    rw [herase_a, hsum_er]
    calc (c a + π * d a) * ((∏ x ∈ s, c x) + π * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y)
        = c a * ∏ x ∈ s, c x + π * (d a * ∏ x ∈ s, c x + c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) +
          (π * π) * (d a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) := by ring
      _ = c a * ∏ x ∈ s, c x + π * (d a * ∏ x ∈ s, c x + c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) := by
          rw [hπ2, zero_mul, add_zero]

private lemma zmod_eq_of_mul_p_eq_zmod_sq {p : ℕ} [Fact p.Prime] {x y : ℕ}
    (h : ((p : ℕ) : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) =
         ((p : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2))) :
    (x : ZMod p) = (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h1 : ((p * x : ℕ) : ZMod (p ^ 2)) = ((p * y : ℕ) : ZMod (p ^ 2)) := by
    simpa [Nat.cast_mul] using h
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 : ((p * x : ℕ) : ℤ) ≡ ((p * y : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr h1
  rw [Int.modEq_iff_dvd] at h2
  have hdvd : (p : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hk' : (p : ℤ) * ((y : ℤ) - (x : ℤ)) = (p : ℤ) * ((p : ℤ) * k) := by
      push_cast at hk; linarith
    exact mul_left_cancel₀ hp0 hk'
  have hmod : (x : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
  have hmodN : x ≡ y [MOD p] := Int.natCast_modEq_iff.mp hmod
  exact (ZMod.natCast_eq_natCast_iff x y p).mpr hmodN

private lemma lehmer_sum {p m : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hm : ¬ p ∣ m) :
    (m : ZMod p) * fq p m = - ∑ j ∈ Ico 1 m, H p m j := by
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  have hm1 : 1 ≤ m ^ (p - 1) := Nat.one_le_pow _ _ hm_pos
  have hdvd_m : p ∣ m ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_one]
    have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one hmz, sub_self]
  set qm := (m ^ (p - 1) - 1) / p
  have hqm : m ^ (p - 1) = 1 + p * qm := by
    have := Nat.mul_div_cancel' hdvd_m; dsimp [qm] at *; omega
  let r : ℕ → ℕ := fun a => (m * a) % p
  let q : ℕ → ℕ := fun a => (m * a) / p
  have hr_mem : ∀ a ∈ Ico 1 p, r a ∈ Ico 1 p := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hrem : m * a % p = 0 := by dsimp [r] at h0; omega
    have hdvd : p ∣ m * a := Nat.dvd_of_mod_eq_zero hrem
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hm h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) ha.2 h2
  have hr_inj : ∀ a1 ∈ Ico 1 p, ∀ a2 ∈ Ico 1 p, r a1 = r a2 → a1 = a2 := by
    intro a1 ha1 a2 ha2 h
    simp only [mem_Ico] at ha1 ha2
    have hz : ((m * a1 : ℕ) : ZMod p) = ((m * a2 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h
    have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    push_cast at hz
    have haeq : (a1 : ZMod p) = (a2 : ZMod p) := mul_left_cancel₀ hmz hz
    rw [ZMod.natCast_eq_natCast_iff] at haeq
    change a1 % p = a2 % p at haeq
    rw [Nat.mod_eq_of_lt ha1.2, Nat.mod_eq_of_lt ha2.2] at haeq
    exact haeq
  have hr_surj : ∀ b ∈ Ico 1 p, ∃ a ∈ Ico 1 p, r a = b := by
    intro b hb
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun a _ => r a)
      (fun a ha => hr_mem a ha)
      (fun a1 a2 ha1 ha2 h => hr_inj a1 ha1 a2 ha2 h)
      (le_refl _) b hb
    rcases hsurj with ⟨a, ha, hab⟩
    exact ⟨a, ha, hab.symm⟩
  set F : ℕ := ∏ a ∈ Ico 1 p, a
  have hprod_r : ∏ a ∈ Ico 1 p, r a = F := by
    exact Finset.prod_bij (fun a _ => r a)
      (fun a ha => hr_mem a ha)
      (fun a1 ha1 a2 ha2 h => hr_inj a1 ha1 a2 ha2 h)
      (fun b hb => by obtain ⟨a, ha, hab⟩ := hr_surj b hb; exact ⟨a, ha, hab⟩)
      (fun _ _ => rfl)
  -- Product identity in ZMod (p^2)
  have hpi2 : ((p : ℕ) : ZMod (p ^ 2)) * ((p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  have hlhs : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
      (F : ZMod (p ^ 2)) + ((p : ℕ) : ZMod (p ^ 2)) * ((qm * F : ℕ) : ZMod (p ^ 2)) := by
    have h1 : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
        ((m : ZMod (p ^ 2)) ^ (Ico 1 p).card) * (F : ZMod (p ^ 2)) := by
      simp_rw [Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, F, Nat.cast_prod]
    rw [h1, Nat.card_Ico, ← Nat.cast_pow, hqm]
    push_cast; ring
  have hrhs : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
      (F : ZMod (p ^ 2)) +
      ((p : ℕ) : ZMod (p ^ 2)) *
        ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod (p ^ 2)) := by
    have hrewrite : ∀ a ∈ Ico 1 p,
        ((m * a : ℕ) : ZMod (p ^ 2)) =
          (r a : ZMod (p ^ 2)) + ((p : ℕ) : ZMod (p ^ 2)) * (q a : ZMod (p ^ 2)) := by
      intro a _
      have hdiv : m * a = r a + p * q a := by
        dsimp [r, q]; have := Nat.div_add_mod (m * a) p; omega
      conv_lhs => rw [hdiv]
      push_cast; ring
    rw [Finset.prod_congr rfl hrewrite]
    rw [prod_add_mul_of_sq_zero ((p : ℕ) : ZMod (p ^ 2)) hpi2]
    have hF1 : ∏ a ∈ Ico 1 p, (r a : ZMod (p ^ 2)) = (F : ZMod (p ^ 2)) := by
      rw [← Nat.cast_prod, hprod_r]
    rw [hF1]
    congr 2
    push_cast
    rfl
  have hmul_p_eq :
      ((p : ℕ) : ZMod (p ^ 2)) * ((qm * F : ℕ) : ZMod (p ^ 2)) =
      ((p : ℕ) : ZMod (p ^ 2)) *
        ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod (p ^ 2)) :=
    add_left_cancel (hlhs.symm.trans hrhs)
  have hmodp : ((qm * F : ℕ) : ZMod p) =
      ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) :=
    zmod_eq_of_mul_p_eq_zmod_sq hmul_p_eq
  have hF_ne : (F : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    simp only [mem_Ico] at ha
    exact zmod_natCast_ne_zero_of_lt (by omega) ha.2
  have hterm : ∀ a ∈ Ico 1 p,
      ((q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) =
        (F : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹) := by
    intro a ha
    have hprod_split : r a * ∏ y ∈ (Ico 1 p).erase a, r y = F := by
      rw [Finset.mul_prod_erase (Ico 1 p) r ha, hprod_r]
    have hra_eq : (r a : ZMod p) = (m : ZMod p) * (a : ZMod p) := by
      dsimp [r]
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.mod_modEq (m * a) p)
    have hra_ne : (r a : ZMod p) ≠ 0 := by
      have hm_mem := hr_mem a ha
      simp only [mem_Ico] at hm_mem
      exact zmod_natCast_ne_zero_of_lt (by omega) hm_mem.2
    have hprod_z : ((∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) =
        (F : ZMod p) * (r a : ZMod p)⁻¹ := by
      have hz : (r a : ZMod p) * ((∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) = (F : ZMod p) := by
        rw [← Nat.cast_mul, hprod_split]
      rw [← hz, mul_comm (r a : ZMod p), mul_assoc, mul_inv_cancel₀ hra_ne, mul_one]
    rw [Nat.cast_mul, hprod_z, hra_eq]
    ring
  have hfq_eq : fq p m = ∑ a ∈ Ico 1 p, (q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹ := by
    have h1 : (F : ZMod p) * fq p m =
        (F : ZMod p) * ∑ a ∈ Ico 1 p, (q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹ := by
      rw [Finset.mul_sum]
      calc (F : ZMod p) * fq p m
          = ((qm * F : ℕ) : ZMod p) := by unfold fq; rw [Nat.cast_mul]; ring
        _ = ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) := hmodp
        _ = ∑ a ∈ Ico 1 p, ((q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) := by push_cast; rfl
        _ = ∑ a ∈ Ico 1 p, (F : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹) :=
            Finset.sum_congr rfl hterm
    exact mul_left_cancel₀ hF_ne h1
  have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmfq : (m : ZMod p) * fq p m = ∑ a ∈ Ico 1 p, (q a : ZMod p) * (a : ZMod p)⁻¹ := by
    rw [hfq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc (m : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹)
          = (q a : ZMod p) * (((m : ZMod p) * (m : ZMod p)⁻¹) * (a : ZMod p)⁻¹) := by rw [mul_inv]; ring
        _ = (q a : ZMod p) * (a : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hmz, one_mul]
  -- Expand q a = ∑ j ∈ Ico 1 m, if j * p < m * a then 1 else 0
  have hq_exp : ∀ a ∈ Ico 1 p,
      (q a : ZMod p) = ∑ j ∈ Ico 1 m, if j * p < m * a then (1 : ZMod p) else 0 := by
    intro a ha
    simp only [mem_Ico] at ha
    have hq_lt : q a < m := by
      dsimp [q]
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    have hfilt_eq : (Ico 1 m).filter (fun j => j * p < m * a) = Ico 1 (q a + 1) := by
      ext j
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨hj1, _⟩, hlt⟩
        refine ⟨hj1, ?_⟩
        have : j ≤ q a := by
          dsimp [q]
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hlt)
        omega
      · rintro ⟨hj1, hjle⟩
        refine ⟨⟨hj1, by omega⟩, ?_⟩
        have hle : j * p ≤ m * a := (Nat.le_div_iff_mul_le hp.pos).mp (by dsimp [q] at hjle; omega)
        exact lt_of_le_of_ne hle (mul_ne_mul_p hp hm (by omega) ha.2).symm
    rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  calc (m : ZMod p) * fq p m
      = ∑ a ∈ Ico 1 p, (∑ j ∈ Ico 1 m, if j * p < m * a then (1 : ZMod p) else 0) * (a : ZMod p)⁻¹ := by
        rw [hmfq]
        exact Finset.sum_congr rfl (fun a ha => by rw [hq_exp a ha])
    _ = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 m, if j * p < m * a then (a : ZMod p)⁻¹ else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
    _ = ∑ j ∈ Ico 1 m, ∑ a ∈ Ico 1 p, if j * p < m * a then (a : ZMod p)⁻¹ else 0 :=
        Finset.sum_comm
    _ = ∑ j ∈ Ico 1 m, ∑ a ∈ (Ico 1 p).filter (fun a => j * p < m * a), (a : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl (fun j _ => (Finset.sum_filter _ _).symm)
    _ = ∑ j ∈ Ico 1 m, (- H p m j) :=
        Finset.sum_congr rfl (fun j _ => sum_inv_gt_eq_neg_H hp3 hm)
    _ = - ∑ j ∈ Ico 1 m, H p m j := Finset.sum_neg_distrib (f := fun j => H p m j)

private lemma A_eq_H_sub_H {p num den : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hnum : num ≤ den) :
    A p num den = H p (2 * den) num - H p den num := by
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  unfold A H
  have hsplit : ∀ k : ℕ, ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) =
      (if Even k then (2 : ZMod p) * (k : ZMod p)⁻¹ else 0) - (k : ZMod p)⁻¹ := by
    intro k
    by_cases hk : Even k
    · rcases hk with ⟨j, rfl⟩
      simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte]
      have h1 : (-1 : ZMod p) ^ (j + j) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [h1]; ring
    · simp only [hk, ↓reduceIte]
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rcases hodd with ⟨j, rfl⟩
      have h1 : (-1 : ZMod p) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [h1]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
  congr 1
  -- Reindex even k = 2 * j
  refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk ⊢
    rcases hk.2 with ⟨j, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : (j + j) / 2 = j := by omega
    rw [this]; linarith
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_Ico] at hk1 hk2
    rcases hk1.2 with ⟨j1, rfl⟩
    rcases hk2.2 with ⟨j2, rfl⟩
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    refine ⟨2 * j, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨⟨by omega, ?_⟩, by linarith⟩, ⟨j, by omega⟩⟩
    have hle : den * (2 * j) < num * p := by linarith
    have hnp : num * p ≤ den * p := Nat.mul_le_mul_right p hnum
    have hden_pos : 0 < den := by
      rcases Nat.eq_zero_or_pos den with rfl | hpos
      · have : num = 0 := by omega
        subst this; simp at hle
      · exact hpos
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hle hnp) (Nat.zero_le den)
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    rcases hk.2 with ⟨j, rfl⟩
    have hdiv : (j + j) / 2 = j := by omega
    have hcast : ((j + j : ℕ) : ZMod p) = (2 : ZMod p) * (j : ZMod p) := by push_cast; ring
    rw [hdiv, hcast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul]

private lemma S1_eq_S2 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
    (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd6 : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd10 : ¬ p ∣ 10 := fun h => by
    rcases hp.dvd_mul.mp (show p ∣ 2 * 5 from h) with h2 | h5
    · exact hnd2 h2
    · exact hnd5 h5
  have hL2 := lehmer_sum (p := p) (m := 2) hp3 hnd2
  have hL3 := lehmer_sum (p := p) (m := 3) hp3 hnd3
  have hL5 := lehmer_sum (p := p) (m := 5) hp3 hnd5
  have hL6 := lehmer_sum (p := p) (m := 6) hp3 hnd6
  have hL10 := lehmer_sum (p := p) (m := 10) hp3 hnd10
  have hIco2 : (Ico 1 2 : Finset ℕ) = {1} := by decide
  have hIco3 : (Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  have hIco5 : (Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hIco6 : (Ico 1 6 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  have hIco10 : (Ico 1 10 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIco2, Finset.sum_singleton] at hL2
  rw [hIco3, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hL3
  rw [hIco5] at hL5; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL5
  rw [hIco6] at hL6; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL6
  rw [hIco10] at hL10; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL10
  -- Symmetries and scalings
  have hs32 : H p 3 2 = H p 3 1 := H_symm (j := 1) hp3 hnd3 (by omega)
  have hs54 : H p 5 4 = H p 5 1 := H_symm (j := 1) hp3 hnd5 (by omega)
  have hs53 : H p 5 3 = H p 5 2 := H_symm (j := 2) hp3 hnd5 (by omega)
  have hs65 : H p 6 5 = H p 6 1 := H_symm (j := 1) hp3 hnd6 (by omega)
  have hs64 : H p 6 4 = H p 6 2 := H_symm (j := 2) hp3 hnd6 (by omega)
  have hs109 : H p 10 9 = H p 10 1 := H_symm (j := 1) hp3 hnd10 (by omega)
  have hs108 : H p 10 8 = H p 10 2 := H_symm (j := 2) hp3 hnd10 (by omega)
  have hs107 : H p 10 7 = H p 10 3 := H_symm (j := 3) hp3 hnd10 (by omega)
  have hs106 : H p 10 6 = H p 10 4 := H_symm (j := 4) hp3 hnd10 (by omega)
  have hsc62 : H p 6 2 = H p 3 1 := H_scale (p := p) (m := 3) (j := 1) (c := 2) (by omega)
  have hsc63 : H p 6 3 = H p 2 1 := H_scale (p := p) (m := 2) (j := 1) (c := 3) (by omega)
  have hsc102 : H p 10 2 = H p 5 1 := H_scale (p := p) (m := 5) (j := 1) (c := 2) (by omega)
  have hsc104 : H p 10 4 = H p 5 2 := H_scale (p := p) (m := 5) (j := 2) (c := 2) (by omega)
  have hsc105 : H p 10 5 = H p 2 1 := H_scale (p := p) (m := 2) (j := 1) (c := 5) (by omega)
  have hfq6 : fq p 6 = fq p 2 + fq p 3 := fq_mul hnd2 hnd3
  have hfq10 : fq p 10 = fq p 2 + fq p 5 := fq_mul hnd2 hnd5
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  -- Deduce A(1/3) = -2 fq(2) and A(1/5) + A(3/5) = -4 fq(2)
  have hA13 : A p 1 3 = -2 * fq p 2 := by
    rw [A_eq_H_sub_H hp3 (by omega)]
    change H p 6 1 - H p 3 1 = -2 * fq p 2
    have h2eq : (2 : ZMod p) * (H p 6 1 - H p 3 1) = (2 : ZMod p) * (-2 * fq p 2) := by
      rw [hs32] at hL3
      rw [hs65, hs64, hsc62, hsc63, hfq6] at hL6
      push_cast at hL2 hL3 hL6
      linear_combination hL6 - 2 * hL3 - hL2
    exact mul_left_cancel₀ hp2 h2eq
  have hA15_35 : A p 1 5 + A p 3 5 = -4 * fq p 2 := by
    rw [A_eq_H_sub_H hp3 (by omega), A_eq_H_sub_H hp3 (by omega)]
    change (H p 10 1 - H p 5 1) + (H p 10 3 - H p 5 3) = -4 * fq p 2
    rw [hs53]
    have h2eq : (2 : ZMod p) * ((H p 10 1 - H p 5 1) + (H p 10 3 - H p 5 2)) =
        (2 : ZMod p) * (-4 * fq p 2) := by
      rw [hs54, hs53] at hL5
      rw [hs109, hs108, hs107, hs106, hsc102, hsc104, hsc105, hfq10] at hL10
      push_cast at hL2 hL5 hL10
      linear_combination hL10 - 2 * hL5 - hL2
    exact mul_left_cancel₀ hp2 h2eq
  -- Relate S1 and S2 to A(1/5), A(1/3), A(3/5)
  have hS1_eq : (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
      A p 1 3 - A p 1 5 := by
    unfold A
    have hsub : (Ico 1 p).filter (fun k => 5 * k < 1 * p) ⊆ (Ico 1 p).filter (fun k => 3 * k < 1 * p) := by
      intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsdiff : ((Ico 1 p).filter (fun k => 3 * k < 1 * p)) \ ((Ico 1 p).filter (fun k => 5 * k < 1 * p)) =
        (range p).filter (fun k => p < 5 * k ∧ 3 * k < p) := by
      ext k
      simp only [mem_sdiff, mem_filter, mem_Ico, mem_range, not_and, not_lt]
      constructor
      · rintro ⟨⟨⟨hk1, hkp⟩, h3⟩, h5⟩
        have hge : p ≤ 5 * k := by have := h5 ⟨hk1, hkp⟩; omega
        have hne : 5 * k ≠ 1 * p := mul_ne_mul_p hp hnd5 (by omega) hkp
        exact ⟨hkp, by omega, by omega⟩
      · rintro ⟨hkp, h5, h3⟩
        exact ⟨⟨⟨by omega, hkp⟩, by omega⟩, fun _ => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hS2_eq : (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
      A p 3 5 - A p 1 3 := by
    unfold A
    have hsub : (Ico 1 p).filter (fun k => 3 * k < 1 * p) ⊆ (Ico 1 p).filter (fun k => 5 * k < 3 * p) := by
      intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsdiff : ((Ico 1 p).filter (fun k => 5 * k < 3 * p)) \ ((Ico 1 p).filter (fun k => 3 * k < 1 * p)) =
        (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p) := by
      ext k
      simp only [mem_sdiff, mem_filter, mem_Ico, mem_range, not_and, not_lt]
      constructor
      · rintro ⟨⟨⟨hk1, hkp⟩, h5⟩, h3⟩
        have hge : p ≤ 3 * k := by have := h3 ⟨hk1, hkp⟩; omega
        have hne : 3 * k ≠ 1 * p := mul_ne_mul_p hp hnd3 (by omega) hkp
        exact ⟨hkp, by omega, by omega⟩
      · rintro ⟨hkp, h3, h5⟩
        exact ⟨⟨⟨by omega, hkp⟩, by omega⟩, fun _ => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hS1_eq, hS2_eq]
  linear_combination 2 * hA13 - hA15_35

/-! ### Part II: 5-section binomial identity and `S₁ + S₂ = 0` for Wall-Sun-Sun primes -/

private def C5 (n r : ℕ) : ℤ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = r % 5), (Nat.choose n k : ℤ)

private lemma C5_mod (n r1 r2 : ℕ) (h : r1 % 5 = r2 % 5) : C5 n r1 = C5 n r2 := by
  unfold C5; simp only [h]

private lemma C5_symm (n r : ℕ) : C5 n (n + 5 - r % 5) = C5 n r := by
  unfold C5
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    refine ⟨by omega, ?_⟩
    omega
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_range] at hk1 hk2
    omega
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    refine ⟨n - b, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by omega⟩
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rw [Nat.choose_symm (by omega)]

private lemma C5_succ (n r : ℕ) : C5 (n + 1) r = C5 n r + C5 n (r + 4) := by
  unfold C5
  have hsplit : ∑ k ∈ (range (n + 2)).filter (fun k => k % 5 = r % 5), (Nat.choose (n + 1) k : ℤ) =
      (if 0 % 5 = r % 5 then (1 : ℤ) else 0) +
      ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose (n + 1) (k + 1) : ℤ) := by
    rw [Finset.sum_filter, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, add_comm]
    congr 1
    rw [Finset.sum_filter]
  rw [hsplit]
  have hrec : ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose (n + 1) (k + 1) : ℤ) =
      (∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n k : ℤ)) +
      (∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n (k + 1) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
  rw [hrec]
  have h1 : (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5) =
      (range (n + 1)).filter (fun k => k % 5 = (r + 4) % 5) := by
    ext k; simp only [mem_filter, mem_range]; constructor <;> rintro ⟨hk, h⟩ <;> exact ⟨hk, by omega⟩
  have h2 : (if 0 % 5 = r % 5 then (1 : ℤ) else 0) +
      ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n (k + 1) : ℤ) =
      ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = r % 5), (Nat.choose n k : ℤ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, add_comm]
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, ite_self, add_zero]
  have h1s : ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n k : ℤ) =
      ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = (r + 4) % 5), (Nat.choose n k : ℤ) := by
    rw [h1]
  linarith

private lemma C5_fib_pair : ∀ n : ℕ,
    (C5 (n + 1) (3 * (n + 1)) - C5 (n + 1) (3 * (n + 1) + 1) = (-1 : ℤ) ^ (n + 1) * (Nat.fib n : ℤ)) ∧
    (C5 (n + 1) (3 * (n + 1) + 1) - C5 (n + 1) (3 * (n + 1) + 2) = (-1 : ℤ) ^ (n + 1) * (Nat.fib (n + 1) : ℤ))
  | 0 => by
    constructor <;> (unfold C5; decide)
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := C5_fib_pair n
    set m := n + 1
    set A := C5 m (3 * m)
    set B := C5 m (3 * m + 1)
    set E := C5 m (3 * m + 2)
    have hBm : C5 m (3 * m + 4) = B := by
      have h := C5_symm m (3 * m + 1)
      have hmod : (m + 5 - (3 * m + 1) % 5) % 5 = (3 * m + 4) % 5 := by omega
      exact (C5_mod m _ _ hmod).symm.trans h
    have hEm : C5 m (3 * m + 3) = E := by
      have h := C5_symm m (3 * m + 2)
      have hmod : (m + 5 - (3 * m + 2) % 5) % 5 = (3 * m + 3) % 5 := by omega
      exact (C5_mod m _ _ hmod).symm.trans h
    have hA' : C5 (m + 1) (3 * (m + 1)) = 2 * E := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1)) = E :=
        (C5_mod m _ (3 * m + 3) (by omega)).trans hEm
      have h2 : C5 m (3 * (m + 1) + 4) = E :=
        C5_mod m _ (3 * m + 2) (by omega)
      rw [h1, h2]; ring
    have hB' : C5 (m + 1) (3 * (m + 1) + 1) = B + E := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1) + 1) = B :=
        (C5_mod m _ (3 * m + 4) (by omega)).trans hBm
      have h2 : C5 m (3 * (m + 1) + 1 + 4) = E :=
        (C5_mod m _ (3 * m + 3) (by omega)).trans hEm
      rw [h1, h2]
    have hE' : C5 (m + 1) (3 * (m + 1) + 2) = A + B := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1) + 2) = A :=
        C5_mod m _ (3 * m) (by omega)
      have h2 : C5 m (3 * (m + 1) + 2 + 4) = B :=
        (C5_mod m _ (3 * m + 4) (by omega)).trans hBm
      rw [h1, h2]
    constructor
    · rw [hA', hB']
      change 2 * E - (B + E) = (-1 : ℤ) ^ (m + 1) * (Nat.fib m : ℤ)
      rw [pow_succ]
      linarith
    · rw [hB', hE']
      change (B + E) - (A + B) = (-1 : ℤ) ^ (m + 1) * (Nat.fib (n + 2) : ℤ)
      rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
      linarith

private lemma C5_diff_eq_fib {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    C5 p (4 * p) - C5 p (3 * p) = (Nat.fib (fibIndex p) : ℤ) := by
  have hp_odd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    have := hp.eq_two_or_odd.resolve_left h2
    exact this
  have hneg1 : (-1 : ℤ) ^ p = -1 := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    rw [hk, pow_succ, pow_mul]; norm_num
  have hnd5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hmod5_ne : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  obtain ⟨h1, h2⟩ := C5_fib_pair (p - 1)
  have hsub1 : p - 1 + 1 = p := by omega
  rw [hsub1, hneg1] at h1 h2
  have hjac : jacobiSym (p : ℤ) 5 = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
    rw [jacobiSym.mod_left]
    have hrem : (p : ℤ) % ((5 : ℕ) : ℤ) = ((p % 5 : ℕ) : ℤ) := by norm_cast
    rw [hrem]
    have hlt : p % 5 < 5 := Nat.mod_lt p (by omega)
    interval_cases (p % 5)
    · omega
    · simp
    · simp [jacobiSym.at_two (by decide : Odd (5 : ℕ))]
    · have h3 : jacobiSym 3 5 = -1 := by
        have hm : jacobiSym 3 5 = jacobiSym (2 * 2 * 2) 5 := by
          rw [jacobiSym.mod_left 3 5, jacobiSym.mod_left (2 * 2 * 2) 5]; norm_num
        rw [hm, jacobiSym.mul_left, jacobiSym.mul_left,
            jacobiSym.at_two (by decide : Odd (5 : ℕ))]
        decide
      simp [h3]
    · have h4 : jacobiSym 4 5 = 1 := by
        rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left,
            jacobiSym.at_two (by decide : Odd (5 : ℕ))]
        decide
      simp [h4]
  have hsym1 : C5 p (3 * p + 4) = C5 p (3 * p + 1) := by
    have h := C5_symm p (3 * p + 1)
    have hmod : (p + 5 - (3 * p + 1) % 5) % 5 = (3 * p + 4) % 5 := by omega
    exact (C5_mod p _ _ hmod).symm.trans h
  have hsym2 : C5 p (3 * p + 3) = C5 p (3 * p + 2) := by
    have h := C5_symm p (3 * p + 2)
    have hmod : (p + 5 - (3 * p + 2) % 5) % 5 = (3 * p + 3) % 5 := by omega
    exact (C5_mod p _ _ hmod).symm.trans h
  have hlt5 : p % 5 < 5 := Nat.mod_lt p (by omega)
  interval_cases hpm : p % 5
  · omega
  · have hfi : fibIndex p = p - 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 1) := C5_mod p _ _ (by omega)
    rw [hfi, h4]; linarith
  · have hfi : fibIndex p = p + 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 2) := C5_mod p _ _ (by omega)
    have hfib : (Nat.fib (p + 1) : ℤ) = (Nat.fib (p - 1) : ℤ) + (Nat.fib p : ℤ) := by
      have : p + 1 = (p - 1) + 2 := by omega
      rw [this, Nat.fib_add_two, Nat.cast_add]
      have : p - 1 + 1 = p := by omega
      rw [this]
    rw [hfi, h4, hfib]; linarith
  · have hfi : fibIndex p = p + 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 2) :=
      (C5_mod p _ (3 * p + 3) (by omega)).trans hsym2
    have hfib : (Nat.fib (p + 1) : ℤ) = (Nat.fib (p - 1) : ℤ) + (Nat.fib p : ℤ) := by
      have : p + 1 = (p - 1) + 2 := by omega
      rw [this, Nat.fib_add_two, Nat.cast_add]
      have : p - 1 + 1 = p := by omega
      rw [this]
    rw [hfi, h4, hfib]; linarith
  · have hfi : fibIndex p = p - 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 1) :=
      (C5_mod p _ (3 * p + 4) (by omega)).trans hsym1
    rw [hfi, h4]; linarith

private lemma choose_pred_zmod {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, k < p → (Nat.choose (p - 1) k : ZMod p) = (-1 : ZMod p) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hp : p.Prime := Fact.out
    have ih := choose_pred_zmod (p := p) k (by omega)
    have hadd : Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) = Nat.choose p (k + 1) := by
      have h1 : p - 1 + 1 = p := by have := hp.pos; omega
      simpa [h1] using (Nat.choose_succ_succ (p - 1) k).symm
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (by omega) hk
    have hzero : (Nat.choose p (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsum : (Nat.choose (p - 1) k : ZMod p) + (Nat.choose (p - 1) (k + 1) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hadd, hzero]
    rw [ih] at hsum
    rw [pow_succ]
    linear_combination hsum

private lemma choose_div_p_zmod {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hmul_gen : ∀ a b : ℕ, (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b with
      | zero => decide
      | succ b => simp [Nat.choose_eq_zero_of_lt]
    | succ a iha =>
      intro b
      cases b with
      | zero => simp
      | succ b =>
        have h1 := iha (b + 1)
        have h2 := iha b
        have h3 := Nat.choose_succ_succ (a + 1) (b + 1)
        have h4 := Nat.choose_succ_succ a b
        nlinarith
  have hmul : k * Nat.choose p k = p * Nat.choose (p - 1) (k - 1) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hp1 : p - 1 + 1 = p := by omega
    have := hmul_gen (p - 1) (k - 1)
    rwa [hp1, hk1] at this
  have hdiv_eq : k * (Nat.choose p k / p) = Nat.choose (p - 1) (k - 1) := by
    have h1 : p * (k * (Nat.choose p k / p)) = p * Nat.choose (p - 1) (k - 1) := by
      calc p * (k * (Nat.choose p k / p))
          = k * (p * (Nat.choose p k / p)) := by ring
        _ = k * Nat.choose p k := by rw [Nat.mul_div_cancel' hdvd]
        _ = p * Nat.choose (p - 1) (k - 1) := hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hz : (k : ZMod p) * ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    rw [← Nat.cast_mul, hdiv_eq]
    exact choose_pred_zmod (k - 1) (by omega)
  have hkz : (k : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt hk0 hkp
  calc ((Nat.choose p k / p : ℕ) : ZMod p)
      = (k : ZMod p)⁻¹ * ((k : ZMod p) * ((Nat.choose p k / p : ℕ) : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hkz, one_mul]
    _ = (k : ZMod p)⁻¹ * (-1 : ZMod p) ^ (k - 1) := by rw [hz]
    _ = (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := mul_comm _ _

private lemma block_sum_eq {p a : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha : a = 1 ∨ a = 2) :
    ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5),
        ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹) =
      (5 : ZMod p)⁻¹ * (-1 : ZMod p) ^ (a + 1) *
        ∑ u ∈ (range p).filter (fun u => a * p < 5 * u ∧ 5 * u < (a + 1) * p),
          ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsq : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [if_pos (by omega), ← two_mul, pow_mul]; norm_num
    · rw [if_neg (by omega), pow_succ, pow_mul]; norm_num
  rw [Finset.mul_sum]
  have ha12 : a = 1 ∨ a = 2 := ha
  refine Finset.sum_bij (fun k _ => (k + a * p) / 5) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico, mem_range] at hk ⊢
    rcases ha12 with rfl | rfl <;> refine ⟨by omega, by omega, by omega⟩
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_Ico] at hk1 hk2
    rcases ha12 with rfl | rfl <;> omega
  · intro u hu
    simp only [mem_filter, mem_range] at hu
    refine ⟨5 * u - a * p, ?_, ?_⟩
    · simp only [mem_filter, mem_Ico]
      rcases ha12 with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rcases ha12 with rfl | rfl <;> omega
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    set u := (k + a * p) / 5
    have hu : 5 * u = k + a * p := by dsimp [u]; rcases ha12 with rfl | rfl <;> omega
    have hk_zmod : (k : ZMod p) = (5 : ZMod p) * (u : ZMod p) := by
      have hcast : ((5 * u : ℕ) : ZMod p) = ((k + a * p : ℕ) : ZMod p) := by rw [hu]
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      linear_combination -hcast
    have hpar : (k - 1) % 2 = (u + (a + 1)) % 2 := by dsimp [u]; rcases ha12 with rfl | rfl <;> omega
    have hpow : (-1 : ZMod p) ^ (k - 1) = (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ u := by
      rw [← pow_add, add_comm (a + 1) u, hsq (k - 1), hsq (u + (a + 1)), hpar]
    rw [hk_zmod, mul_inv, hpow]
    ring

theorem _root_.solution (p : ℕ) (hp7 : 7 ≤ p) (hw : IsWSS p) :
    (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) ∧
    (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) := by
  haveI : Fact p.Prime := ⟨hw.1⟩
  have hp : p.Prime := hw.1
  have hS1_eq_S2 := S1_eq_S2 (p := p) hp7
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  have hp5 : (5 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 5) (by omega) (by omega)
  have hmod5_ne : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  -- Rewrite C5 p (4*p) and C5 p (3*p) over Ico 1 p (since k=0 and k=p do not match 4*p or 3*p mod 5)
  have hfilt_eq : ∀ a : ℕ, (a = 1 ∨ a = 2) →
      (range (p + 1)).filter (fun k => k % 5 = ((5 - a) * p) % 5) =
      (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5) := by
    intro a ha
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hk, hmod⟩
      have hk0 : k ≠ 0 := by intro h; subst h; rcases ha with rfl | rfl <;> omega
      have hkp : k ≠ p := by intro h; subst h; rcases ha with rfl | rfl <;> omega
      exact ⟨⟨by omega, by omega⟩, hmod⟩
    · rintro ⟨⟨_, hkp⟩, hmod⟩
      exact ⟨by omega, hmod⟩
  -- Divide C5 p (4*p) - C5 p (3*p) = fib (fibIndex p) by p
  have hC_div : ∀ a : ℕ, (a = 1 ∨ a = 2) →
      C5 p ((5 - a) * p) =
        (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5),
          ((Nat.choose p k / p : ℕ) : ℤ) := by
    intro a ha
    unfold C5
    rw [hfilt_eq a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [mem_filter, mem_Ico] at hk
    have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hk.1.2
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdiff := C5_diff_eq_fib hp hp7
  have h4 := hC_div 1 (Or.inl rfl)
  have h3 := hC_div 2 (Or.inr rfl)
  have h4' : C5 p (4 * p) =
      (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5),
        ((Nat.choose p k / p : ℕ) : ℤ) := h4
  have h3' : C5 p (3 * p) =
      (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5),
        ((Nat.choose p k / p : ℕ) : ℤ) := h3
  -- From p^2 ∣ fib (fibIndex p), deduce p ∣ (sum4 - sum3)
  rcases hw.2 with ⟨m, hm⟩
  have hdiv_int :
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) -
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) =
      (p : ℤ) * (m : ℤ) := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul : (p : ℤ) *
        ((∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) -
         (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ))) =
        (p : ℤ) * ((p : ℤ) * (m : ℤ)) := by
      have hmZ : (Nat.fib (fibIndex p) : ℤ) = (p : ℤ) * ((p : ℤ) * (m : ℤ)) := by
        rw [hm]; push_cast; ring
      linarith
    exact mul_left_cancel₀ hp0 hmul
  -- Cast hdiv_int to ZMod p
  have hzero_zmod :
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹)) -
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹)) = 0 := by
    have hc := congr_arg (Int.cast : ℤ → ZMod p) hdiv_int
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self, zero_mul] at hc
    have hrew : ∀ r : ℕ,
        (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = r % 5), ((Nat.choose p k / p : ℕ) : ZMod p)) =
        ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = r % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹) := by
      intro r
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [mem_filter, mem_Ico] at hk
      exact choose_div_p_zmod (by omega) hk.1.2
    rw [hrew (4 * p), hrew (3 * p)] at hc
    exact hc
  -- Apply block_sum_eq for a = 1 and a = 2
  have hb1 := block_sum_eq (p := p) (a := 1) hp7 (Or.inl rfl)
  have hb2 := block_sum_eq (p := p) (a := 2) hp7 (Or.inr rfl)
  norm_num at hb1 hb2
  rw [hb1, hb2] at hzero_zmod
  have hB12 :
      (∑ u ∈ (range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) +
      (∑ u ∈ (range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) = 0 := by
    have h5inv : (5 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hp5
    have hfac : (5 : ZMod p)⁻¹ *
        ((∑ u ∈ (range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) +
         (∑ u ∈ (range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹))) = 0 := by
      linear_combination hzero_zmod
    exact (mul_eq_zero.mp hfac).resolve_left h5inv
  -- Both (S1 + S2) and (B1 + B2) equal the sum over p < 5 * u ∧ 5 * u < 3 * p
  have hdisj_B : Disjoint ((range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p))
      ((range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp only [mem_filter] at h1 h2; omega
  have hunion_B :
      ((range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p)) ∪
      ((range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p)) =
      (range p).filter (fun u => p < 5 * u ∧ 5 * u < 3 * p) := by
    ext u
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨hu, h1, h2⟩ | ⟨hu, h1, h2⟩) <;> exact ⟨hu, by omega, by omega⟩
    · rintro ⟨hu, h1, h2⟩
      have hne : 5 * u ≠ 2 * p := mul_ne_mul_p hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (by omega) hu
      by_cases hlt : 5 * u < 2 * p
      · left; exact ⟨hu, h1, hlt⟩
      · right; exact ⟨hu, by omega, h2⟩
  have hdisj_S : Disjoint ((range p).filter (fun k => p < 5 * k ∧ 3 * k < p))
      ((range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_filter] at h1 h2; omega
  have hunion_S :
      ((range p).filter (fun k => p < 5 * k ∧ 3 * k < p)) ∪
      ((range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p)) =
      (range p).filter (fun k => p < 5 * k ∧ 5 * k < 3 * p) := by
    ext k
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩) <;> exact ⟨hk, by omega, by omega⟩
    · rintro ⟨hk, h1, h2⟩
      have hne : 3 * k ≠ 1 * p := mul_ne_mul_p hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (by omega) hk
      by_cases hlt : 3 * k < p
      · left; exact ⟨hk, h1, hlt⟩
      · right; exact ⟨hk, by omega, h2⟩
  have hS12 :
      (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) +
      (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) = 0 := by
    rw [← Finset.sum_union hdisj_S, hunion_S, ← hunion_B, Finset.sum_union hdisj_B]
    exact hB12
  have hS1_zero : ∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0 := by
    have h2S : (2 : ZMod p) * ∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0 := by
      linear_combination hS12 + hS1_eq_S2
    exact (mul_eq_zero.mp h2S).resolve_left hp2
  exact ⟨hS1_zero, hS1_eq_S2.symm.trans hS1_zero⟩

end Nishibuchi2026
