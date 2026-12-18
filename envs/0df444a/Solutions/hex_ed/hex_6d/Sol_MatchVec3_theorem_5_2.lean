-- Prove2me | solution 1 for MatchVec3.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T00:29:32.976478+00:00
-- url     : https://prove2.me/submissions/8859c0d8-ef15-47e6-899a-67c15ad8d1e3

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily
import Definitions.hex_3c.hex_e4.Def_MatchVec3_ResidueStructure
import Definitions.hex_e2.hex_b6.Def_MatchVec3_OffDiagIn
import Definitions.hex_7b.hex_d9.Def_MatchVec3_fiberMax

namespace MatchVec3Proof

open scoped BigOperators Matrix
private def localMatchingNumber {K : ℕ} (F : Finset (Finset (Fin K))) : ℕ :=
  (F.powerset.filter fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B).sup Finset.card

private def localTensorVec {F : Type*} [CommMonoid F] {h R : ℕ} (w : Fin h → Fin R → F) :
    (Fin h → Fin R) → F :=
  fun idx => ∏ ℓ, w ℓ (idx ℓ)


/-! ### Part 1: Combinatorial & Binomial Helpers for Lemma 4.1 -/

lemma choose_modEq_mod_pow {p a S r : ℕ} [Fact p.Prime] (hr : r < p ^ a) :
    (S.choose r : ZMod p) = ((S % p ^ a).choose r : ZMod p) := by
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := S) (k := r) (p := p) a
  have h2 := Choose.choose_modEq_choose_mul_prod_range_choose (n := S % p ^ a) (k := r) (p := p) a
  rw [Nat.div_eq_of_lt hr, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1 h2
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2
  push_cast at h1 h2
  rw [h1, h2]
  have hprod : (∏ i ∈ Finset.range a, ((S / p ^ i % p).choose (r / p ^ i % p) : ZMod p)) =
      ∏ i ∈ Finset.range a, (((S % p ^ a) / p ^ i % p).choose (r / p ^ i % p) : ZMod p) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow : p ^ a = p ^ i * p ^ (a - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hp_dvd : p ∣ p ^ (a - i) := dvd_pow_self p (by omega)
    have hdiv_eq : (S % p ^ a) / p ^ i = (S / p ^ i) % p ^ (a - i) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hdiv_eq, Nat.mod_mod_of_dvd _ hp_dvd]
  rw [hprod]

lemma choose_mod_p_of_dvd {p a S : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hdvd : p ^ a ∣ S) :
    (S.choose (p ^ (a - 1)) : ZMod p) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpos : 0 < p ^ (a - 1) := Nat.pow_pos (Fact.out : p.Prime).pos
  have hr : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp (by omega)
  rw [choose_modEq_mod_pow hr, Nat.mod_eq_zero_of_dvd hdvd,
    Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero]

lemma choose_mod_p_of_dvd_not_dvd {p a S : ℕ} [Fact p.Prime] (ha : 1 ≤ a)
    (hdvd : p ^ (a - 1) ∣ S) (hndvd : ¬ p ^ a ∣ S) :
    (S.choose (p ^ (a - 1)) : ZMod p) ≠ 0 := by
  obtain ⟨t, ht⟩ := hdvd
  have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose (p := p) (k := a - 1) (a := t) (b := 1)
  rw [mul_one, ← ht, Nat.choose_one_right] at h1
  rw [← ZMod.intCast_eq_intCast_iff] at h1
  push_cast at h1
  rw [h1]
  intro htz
  rw [ZMod.natCast_eq_zero_iff] at htz
  apply hndvd
  obtain ⟨u, hu⟩ := htz
  refine ⟨u, ?_⟩
  calc S = p ^ (a - 1) * (p * u) := by rw [ht, hu]
    _ = (p ^ (a - 1) * p) * u := by ring
    _ = p ^ a * u := by rw [← pow_succ, Nat.sub_add_cancel ha]

lemma sum_subtype_eq_sum_ite {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Finset.sum_filter (s := Finset.univ)]
  refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma choose_sum_nat {n : ℕ} :
    ∀ (r : ℕ) (f : Fin n → ℕ),
      (∑ k : Fin n, f k).choose r =
        ∑ c : {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r},
          ∏ k : Fin n, (f k).choose (c.1 k : ℕ) := by
  induction n with
  | zero =>
    intro r f
    cases r with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_right]
      have : Unique {c : Fin 0 → Fin 1 // ∑ k, (c k : ℕ) = 0} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      simp
    | succ r =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_succ]
      have : IsEmpty {c : Fin 0 → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1} :=
        ⟨fun x => by simpa using x.2⟩
      simp
  | succ n ih =>
    intro r f
    rw [Fin.sum_univ_succ, Nat.add_choose_eq]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (r + 1), (f 0).choose i * (∑ k : Fin n, f k.succ).choose (r - i) =
        ∑ i : Fin (r + 1),
          ∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
            (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (f 0).choose i * (∑ k : Fin n, f k.succ).choose (r - i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (r - i.val) (fun k => f k.succ), Finset.mul_sum]
      let G : {c : Fin n → Fin (r - i.val + 1) // ∑ k, (c k : ℕ) = r - i.val} ≃
          {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r} :=
        { toFun := fun c => ⟨fun k => ⟨(c.1 k).val, by have := (c.1 k).isLt; omega⟩, by
            have h1 : ∑ k : Fin n, (⟨(c.1 k).val, by have := (c.1 k).isLt; omega⟩ : Fin (r + 1)).val =
                ∑ k : Fin n, (c.1 k).val := rfl
            rw [h1, c.2]
            have := i.isLt
            omega⟩
          invFun := fun c => ⟨fun k => ⟨(c.1 k).val, by
            have hc := c.2
            have hk : (c.1 k).val ≤ ∑ j : Fin n, (c.1 j).val :=
              Finset.single_le_sum (f := fun j : Fin n => (c.1 j).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            omega⟩, by
            have h1 : ∑ k : Fin n, (⟨(c.1 k).val, by
                have hc := c.2
                have hk : (c.1 k).val ≤ ∑ j : Fin n, (c.1 j).val :=
                  Finset.single_le_sum (f := fun j : Fin n => (c.1 j).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
                omega⟩ : Fin (r - i.val + 1)).val = ∑ k : Fin n, (c.1 k).val := rfl
            rw [h1]
            have := c.2
            omega⟩
          left_inv := fun c => by ext k; rfl
          right_inv := fun c => by ext k; rfl }
      exact Fintype.sum_equiv G
        (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ))
        (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ))
        (fun _ => rfl)
    rw [hsum]
    have hsigma :
        (∑ i : Fin (r + 1), ∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
          (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ)) =
        ∑ p : {p : Fin (r + 1) × (Fin n → Fin (r + 1)) // p.1.val + ∑ k, (p.2 k : ℕ) = r},
          (f 0).choose p.1.1.val * ∏ k : Fin n, (f k.succ).choose (p.1.2 k : ℕ) := by
      have hinner : ∀ i : Fin (r + 1),
          (∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
            (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ)) =
          ∑ c : Fin n → Fin (r + 1),
            if i.val + ∑ k, (c k : ℕ) = r then
              (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c k : ℕ)
            else 0 := fun i =>
        sum_subtype_eq_sum_ite (fun c : Fin n → Fin (r + 1) => i.val + ∑ k, (c k : ℕ) = r)
          (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c k : ℕ))
      simp_rw [hinner]
      rw [← Fintype.sum_prod_type']
      symm
      exact sum_subtype_eq_sum_ite
        (fun p : Fin (r + 1) × (Fin n → Fin (r + 1)) => p.1.val + ∑ k, (p.2 k : ℕ) = r)
        (fun p => (f 0).choose p.1.val * ∏ k : Fin n, (f k.succ).choose (p.2 k : ℕ))
    rw [hsigma]
    let F : {p : Fin (r + 1) × (Fin n → Fin (r + 1)) // p.1.val + ∑ k, (p.2 k : ℕ) = r} ≃
        {c : Fin (n + 1) → Fin (r + 1) // ∑ k, (c k : ℕ) = r} :=
      { toFun := fun p => ⟨Fin.cons p.1.1 p.1.2, by
          rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ, p.2]⟩
        invFun := fun c => ⟨(c.1 0, fun k => c.1 k.succ), by
          have := c.2; rw [Fin.sum_univ_succ] at this; exact this⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun c => Subtype.ext (funext (Fin.cases rfl (fun _ => rfl))) }
    exact Fintype.sum_equiv F
      (fun p => (f 0).choose p.1.1.val * ∏ k : Fin n, (f k.succ).choose (p.1.2 k : ℕ))
      (fun c => ∏ k : Fin (n + 1), (f k).choose (c.1 k : ℕ))
      (fun p => by dsimp [F]; rw [Fin.prod_univ_succ]; rfl)

lemma card_tuple_sum_le {n : ℕ} :
    ∀ r : ℕ, 0 < n → Fintype.card {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} ≤ n ^ r
  | 0, hn => by
    have : Subsingleton {c : Fin n → Fin 1 // ∑ k, (c k : ℕ) = 0} :=
      ⟨fun a b => Subtype.ext (funext fun k => Fin.ext (by omega))⟩
    calc Fintype.card {c : Fin n → Fin 1 // ∑ k, (c k : ℕ) = 0} ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr this
      _ = n ^ 0 := (pow_zero n).symm
  | r + 1, hn => by
    have ih := card_tuple_sum_le r hn
    let stepFn (k₀ : Fin n) (c : Fin n → Fin (r + 1)) (k : Fin n) : Fin (r + 2) :=
      if k = k₀ then ⟨(c k).val + 1, by omega⟩ else ⟨(c k).val, by omega⟩
    have hstepFn_val : ∀ k₀ c k, (stepFn k₀ c k : ℕ) = if k = k₀ then (c k).val + 1 else (c k).val :=
      fun k₀ c k => by by_cases hk : k = k₀ <;> simp [stepFn, hk]
    let step : Fin n × {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} →
        {c : Fin n → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1} :=
      fun ⟨k₀, c⟩ => ⟨stepFn k₀ c.1, by
        simp_rw [hstepFn_val]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), if_pos rfl]
        have hrest : (∑ k ∈ Finset.univ.erase k₀, if k = k₀ then (c.1 k).val + 1 else (c.1 k).val) =
            ∑ k ∈ Finset.univ.erase k₀, (c.1 k).val :=
          Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
        rw [hrest]
        have hsum := c.2
        rw [← Finset.add_sum_erase Finset.univ (fun k => (c.1 k).val) (Finset.mem_univ k₀)] at hsum
        omega⟩
    have hsurj : Function.Surjective step := by
      rintro ⟨c, hc⟩
      have hne : ∃ k₀ : Fin n, (c k₀).val ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ k : Fin n, (c k).val = 0 := Finset.sum_eq_zero fun k _ => h0 k
        omega
      obtain ⟨k₀, hk₀⟩ := hne
      let predFn (k : Fin n) : Fin (r + 1) :=
        if hk : k = k₀ then ⟨(c k).val - 1, by
          have hc0 : (c k₀).val ≤ ∑ j : Fin n, (c j).val :=
            Finset.single_le_sum (f := fun j : Fin n => (c j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
          subst hk; omega⟩
        else ⟨(c k).val, by
          have hc_sum := hc
          rw [← Finset.add_sum_erase Finset.univ (fun j => (c j).val) (Finset.mem_univ k₀)] at hc_sum
          have hk_le : (c k).val ≤ ∑ j ∈ Finset.univ.erase k₀, (c j).val :=
            Finset.single_le_sum (f := fun j : Fin n => (c j).val) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          omega⟩
      have hpredFn_val : ∀ k : Fin n, (predFn k : ℕ) = if k = k₀ then (c k).val - 1 else (c k).val :=
        fun k => by by_cases hk : k = k₀ <;> simp [predFn, hk]
      let c' : {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} :=
        ⟨predFn, by
          simp_rw [hpredFn_val]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), if_pos rfl]
          have hrest : ∑ k ∈ Finset.univ.erase k₀, (if k = k₀ then (c k).val - 1 else (c k).val) =
              ∑ k ∈ Finset.univ.erase k₀, (c k).val :=
            Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [hrest]
          have hc_sum := hc
          rw [← Finset.add_sum_erase Finset.univ (fun j => (c j).val) (Finset.mem_univ k₀)] at hc_sum
          omega⟩
      refine ⟨⟨k₀, c'⟩, Subtype.ext (funext fun k => Fin.ext ?_)⟩
      change (stepFn k₀ c'.1 k : ℕ) = (c k).val
      rw [hstepFn_val]
      change (if k = k₀ then (predFn k : ℕ) + 1 else (predFn k : ℕ)) = (c k).val
      rw [hpredFn_val]
      by_cases hk : k = k₀
      · subst hk; simp; omega
      · simp [hk]
    calc Fintype.card {c : Fin n → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1}
        ≤ Fintype.card (Fin n × {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r}) :=
          Fintype.card_le_of_surjective step hsurj
      _ = n * Fintype.card {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} := by
          rw [Fintype.card_prod, Fintype.card_fin]
      _ ≤ n * n ^ r := Nat.mul_le_mul_left n ih
      _ = n ^ (r + 1) := (pow_succ' n r).symm

theorem lemma_4_1 (m p q a b : ℕ) : ∃ d : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ α β : ZMod m,
    MatchVec3.ResidueStructure m p q a b α β →
    ∃ (Δ : (Fin n → ZMod m) → (Fin n → ZMod m) → ZMod p) (R : ℕ)
      (Φ Ψ : (Fin n → ZMod m) → Fin R → ZMod p),
      (∀ x y, x ⬝ᵥ y = β → Δ x y = 1) ∧
      (∀ x y, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = α → Δ x y = 0) ∧
      R ≤ n ^ d ∧
      (∀ x y, Δ x y = Φ x ⬝ᵥ Ψ y) ∧
      (∀ (h : ℕ), 1 ≤ h →
        R ^ h ≤ n ^ (d * h) ∧
        (∀ x y : Fin h → Fin n → ZMod m,
          ∏ ℓ, Δ (x ℓ) (y ℓ) =
            localTensorVec (fun ℓ => Φ (x ℓ)) ⬝ᵥ localTensorVec (fun ℓ => Ψ (y ℓ))) ∧
        (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
          (x : Fin h → ι → Fin n → ZMod m) (y : Fin h → κ → Fin n → ZMod m),
          (Matrix.of fun i j => ∏ ℓ, Δ (x ℓ i) (y ℓ j)).rank ≤ n ^ (d * h))) := by
  let r : ℕ := p ^ (a - 1)
  refine ⟨r * (m + 1), fun n hn α β hRes => ?_⟩
  have : Fact p.Prime := ⟨hRes.p_prime⟩
  have hm_pos : 0 < m := by
    rw [hRes.m_eq]
    exact Nat.mul_pos (pow_pos hRes.p_prime.pos a) (pow_pos hRes.q_prime.pos b)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hpa_dvd_m : p ^ a ∣ m := ⟨q ^ b, hRes.m_eq⟩
  have hβ_choose_ne : ((β.val.choose r : ZMod p)) ≠ 0 :=
    choose_mod_p_of_dvd_not_dvd hRes.a_pos
      ((dvd_mul_right (p ^ (a - 1)) (q ^ b)).trans hRes.β_dvd) hRes.β_not_dvd
  let c₀ : ZMod p := ((β.val.choose r : ZMod p))⁻¹
  let S_nat (x y : Fin n → ZMod m) : ℕ := ∑ k : Fin n, (x k).val * (y k).val
  have hS_cast : ∀ x y : Fin n → ZMod m, (S_nat x y : ZMod m) = x ⬝ᵥ y := fun x y => by
    simp [S_nat, dotProduct, Nat.cast_sum, Nat.cast_mul]
  let Δ : (Fin n → ZMod m) → (Fin n → ZMod m) → ZMod p := fun x y =>
    c₀ * ((S_nat x y).choose r : ZMod p)
  let CType := {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r}
  let supp (c : CType) := {k : Fin n // 0 < (c.1 k : ℕ)}
  let Idx := Σ c : CType, (supp c → Fin m)
  let e := Fintype.equivFin Idx
  let R := Fintype.card Idx
  let Φ_idx (x : Fin n → ZMod m) (idx : Idx) : ZMod p :=
    c₀ * ∏ k : supp idx.1, if (x k.1).val = (idx.2 k).val then (1 : ZMod p) else 0
  let Ψ_idx (y : Fin n → ZMod m) (idx : Idx) : ZMod p :=
    ∏ k : supp idx.1, (((idx.2 k).val * (y k.1).val).choose (idx.1.1 k.1 : ℕ) : ZMod p)
  let Φ : (Fin n → ZMod m) → Fin R → ZMod p := fun x j => Φ_idx x (e.symm j)
  let Ψ : (Fin n → ZMod m) → Fin R → ZMod p := fun y j => Ψ_idx y (e.symm j)
  have hΔ_eq : ∀ x y, Δ x y = Φ x ⬝ᵥ Ψ y := by
    intro x y
    rw [dotProduct, ← Fintype.sum_equiv e (fun idx => Φ_idx x idx * Ψ_idx y idx)
      (fun j => Φ x j * Ψ y j) (fun idx => by simp [Φ, Ψ])]
    rw [Fintype.sum_sigma]
    have hterm : ∀ c : CType,
        (∑ u : supp c → Fin m, Φ_idx x ⟨c, u⟩ * Ψ_idx y ⟨c, u⟩) =
        c₀ * ∏ k : Fin n, (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) := by
      intro c
      let u₀ : supp c → Fin m := fun k => ⟨(x k.1).val, ZMod.val_lt (x k.1)⟩
      rw [Finset.sum_eq_single u₀]
      · have hprod1 : (∏ k : supp c, if (x k.1).val = (u₀ k).val then (1 : ZMod p) else 0) = 1 :=
          Finset.prod_eq_one fun k _ => if_pos rfl
        have hprod2 : (∏ k : supp c, (((u₀ k).val * (y k.1).val).choose (c.1 k.1 : ℕ) : ZMod p)) =
            ∏ k : Fin n, (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) := by
          have hsub : (∏ k : supp c, (((x k.1).val * (y k.1).val).choose (c.1 k.1 : ℕ) : ZMod p)) =
              ∏ k : Fin n, if 0 < (c.1 k : ℕ) then
                (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) else 1 := by
            rw [← Finset.prod_filter (s := Finset.univ)]
            refine Finset.prod_bij (fun k _ => k.1)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hk : 0 < (c.1 k : ℕ)
          · rw [if_pos hk]
          · have hk0 : (c.1 k : ℕ) = 0 := by omega
            rw [if_neg hk, hk0, Nat.choose_zero_right, Nat.cast_one]
        dsimp [Φ_idx, Ψ_idx]
        rw [hprod1, mul_one]
        exact congrArg (c₀ * ·) hprod2
      · intro u _ hu
        have hne : ∃ k : supp c, (x k.1).val ≠ (u k).val := by
          by_contra hall
          push Not at hall
          apply hu
          funext k
          exact Fin.ext (hall k).symm
        obtain ⟨k, hk⟩ := hne
        have hzero : (∏ j : supp c, if (x j.1).val = (u j).val then (1 : ZMod p) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
        simp [Φ_idx, hzero]
      · intro h; exact False.elim (h (Finset.mem_univ u₀))
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp [Δ, S_nat]
    rw [choose_sum_nat]
    congr 1
    push_cast
    rfl
  have hR_le : R ≤ n ^ (r * (m + 1)) := by
    have hcard_c : Fintype.card CType ≤ n ^ r := card_tuple_sum_le r (by omega)
    have hcard_supp : ∀ c : CType, Fintype.card (supp c) ≤ r := fun c => by
      have h1 : Fintype.card (supp c) = ∑ _k : supp c, 1 := by simp
      have h2 : ∑ _k : supp c, 1 ≤ ∑ k : supp c, (c.1 k.1 : ℕ) :=
        Finset.sum_le_sum fun k _ => k.2
      have h3 : ∑ k : supp c, (c.1 k.1 : ℕ) ≤ ∑ k : Fin n, (c.1 k : ℕ) := by
        rw [sum_subtype_eq_sum_ite (fun k : Fin n => 0 < (c.1 k : ℕ)) (fun k => (c.1 k : ℕ))]
        refine Finset.sum_le_sum fun k _ => by split_ifs <;> omega
      omega
    have hcard_u : ∀ c : CType, Fintype.card (supp c → Fin m) ≤ m ^ r := fun c => by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right hm_pos (hcard_supp c)
    have hm_le_pow : m ≤ n ^ m := by
      have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
      exact hm_lt.le.trans (Nat.pow_le_pow_left hn m)
    have hmr : m ^ r ≤ n ^ (m * r) := by
      calc m ^ r ≤ (n ^ m) ^ r := Nat.pow_le_pow_left hm_le_pow r
        _ = n ^ (m * r) := (pow_mul n m r).symm
    calc R = ∑ c : CType, Fintype.card (supp c → Fin m) := Fintype.card_sigma
      _ ≤ ∑ _c : CType, m ^ r := Finset.sum_le_sum fun c _ => hcard_u c
      _ = Fintype.card CType * m ^ r := by simp
      _ ≤ n ^ r * n ^ (m * r) := Nat.mul_le_mul hcard_c hmr
      _ = n ^ (r + m * r) := (pow_add n _ _).symm
      _ = n ^ (r * (m + 1)) := by congr 1; ring
  refine ⟨Δ, R, Φ, Ψ, ?_, ?_, hR_le, hΔ_eq, ?_⟩
  · intro x y hxy
    have hmod : S_nat x y % p ^ a = β.val % p ^ a := by
      have hcast : (S_nat x y : ZMod m) = (β.val : ZMod m) := by
        rw [hS_cast, hxy, ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_natCast_iff] at hcast
      have hmodm : S_nat x y ≡ β.val [MOD m] := hcast
      exact hmodm.of_dvd hpa_dvd_m
    have hch : ((S_nat x y).choose r : ZMod p) = (β.val.choose r : ZMod p) := by
      have hr_lt : r < p ^ a := Nat.pow_lt_pow_right hRes.p_prime.one_lt (by have := hRes.a_pos; omega)
      rw [choose_modEq_mod_pow hr_lt, hmod, ← choose_modEq_mod_pow hr_lt]
    dsimp [Δ]
    rw [hch]
    exact inv_mul_cancel₀ hβ_choose_ne
  · intro x y hxy
    have hdvd : p ^ a ∣ S_nat x y := by
      rcases hxy with h0 | hα
      · have hcast : (S_nat x y : ZMod m) = 0 := by rw [hS_cast, h0]
        rw [ZMod.natCast_eq_zero_iff] at hcast
        exact hpa_dvd_m.trans hcast
      · have hcast : (S_nat x y : ZMod m) = (α.val : ZMod m) := by
          rw [hS_cast, hα, ZMod.natCast_zmod_val]
        rw [ZMod.natCast_eq_natCast_iff] at hcast
        have hpa_mod : S_nat x y ≡ α.val [MOD p ^ a] := hcast.of_dvd hpa_dvd_m
        have hα_pa : p ^ a ∣ α.val :=
          (dvd_mul_right (p ^ a) (q ^ (b - 1))).trans hRes.α_dvd
        exact (Nat.dvd_iff_mod_eq_zero).mpr (by rw [hpa_mod, Nat.mod_eq_zero_of_dvd hα_pa])
    dsimp [Δ]
    rw [choose_mod_p_of_dvd hRes.a_pos hdvd, mul_zero]
  · intro h _
    refine ⟨?_, ?_, ?_⟩
    · calc R ^ h ≤ (n ^ (r * (m + 1))) ^ h := Nat.pow_le_pow_left hR_le h
        _ = n ^ (r * (m + 1) * h) := (pow_mul n _ _).symm
    · intro x y
      simp_rw [hΔ_eq, dotProduct]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [localTensorVec, Finset.prod_mul_distrib]
    · intro ι κ _ _ x y
      let A : Matrix ι (Fin h → Fin R) (ZMod p) :=
        Matrix.of fun i idx => localTensorVec (fun ℓ => Φ (x ℓ i)) idx
      let B : Matrix (Fin h → Fin R) κ (ZMod p) :=
        Matrix.of fun idx j => localTensorVec (fun ℓ => Ψ (y ℓ j)) idx
      have hM : (Matrix.of fun i j => ∏ ℓ, Δ (x ℓ i) (y ℓ j)) = A * B := by
        ext i j
        rw [Matrix.of_apply, Matrix.mul_apply]
        have hprod : ∏ ℓ : Fin h, Δ (x ℓ i) (y ℓ j) =
            localTensorVec (fun ℓ => Φ (x ℓ i)) ⬝ᵥ
              localTensorVec (fun ℓ => Ψ (y ℓ j)) := by
          simp_rw [hΔ_eq, dotProduct]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp [localTensorVec, Finset.prod_mul_distrib]
        exact hprod
      rw [hM]
      have hA_rank : A.rank ≤ R ^ h := by
        let eι := (Fintype.equivFin ι).symm
        let ec := (Fintype.equivFin (Fin h → Fin R)).symm
        have hA_eq : A = (A.submatrix eι ec).submatrix (Fintype.equivFin ι)
            (Fintype.equivFin (Fin h → Fin R)) := by
          ext i j
          simp [eι, ec]
        rw [hA_eq]
        calc ((A.submatrix eι ec).submatrix (Fintype.equivFin ι)
              (Fintype.equivFin (Fin h → Fin R))).rank
            ≤ (A.submatrix eι ec).rank := Matrix.rank_submatrix_le _ _ _
          _ ≤ Fintype.card (Fin h → Fin R) := Matrix.rank_le_width _
          _ = R ^ h := by simp
      calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
        _ ≤ R ^ h := hA_rank
        _ ≤ n ^ (r * (m + 1) * h) := by
          calc R ^ h ≤ (n ^ (r * (m + 1))) ^ h := Nat.pow_le_pow_left hR_le h
            _ = n ^ (r * (m + 1) * h) := (pow_mul n _ _).symm

/-! ### Part 2: Matching Number Bound, Fiber Recurrence, and Theorem 5.2 -/

lemma isMVFamily_injective_left {m n K : ℕ} {U V : Fin K → Fin n → ZMod m}
    (hMVF : MatchVec3.IsMVFamily U V) : Function.Injective U := by
  intro i j hij
  by_contra hne
  have h1 := hMVF.2 j i (Ne.symm hne)
  rw [← hij, hMVF.1 i] at h1
  exact h1 rfl

lemma fiberMax_one_le {m n K : ℕ} {U V : Fin K → Fin n → ZMod m}
    (hMVF : MatchVec3.IsMVFamily U V) : MatchVec3.fiberMax U 1 ≤ 1 := by
  unfold MatchVec3.fiberMax
  refine Finset.sup_le fun A _ => ?_
  rw [Finset.card_le_one]
  intro B hB C hC
  simp only [MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and] at hB hC
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB.1
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hC.1
  simp only [Finset.sum_singleton] at hB hC
  have hij : i = j := isMVFamily_injective_left hMVF (hB.2.trans hC.2.symm)
  subst hij
  rfl

lemma fiberMax_zero_le {m n K : ℕ} (U : Fin K → Fin n → ZMod m) :
    MatchVec3.fiberMax U 0 ≤ 1 := by
  unfold MatchVec3.fiberMax
  refine Finset.sup_le fun A _ => ?_
  rw [Finset.card_le_one]
  intro B hB C hC
  simp only [MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and] at hB hC
  rw [Finset.card_eq_zero.mp hB.1, Finset.card_eq_zero.mp hC.1]

lemma exists_fiber_card_mul_ge {L d : ℕ} (hd : 1 ≤ d) (idx : Fin L → Fin d) :
    ∃ ℓ : Fin d, L ≤ d * (Finset.univ.filter fun h : Fin L => idx h = ℓ).card := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  rcases Finset.exists_max_image Finset.univ
    (fun ℓ : Fin d => (Finset.univ.filter fun h : Fin L => idx h = ℓ).card) hne with
    ⟨ℓ₀, _, hmax⟩
  refine ⟨ℓ₀, ?_⟩
  have hsum : L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L => idx h = ℓ).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin d)))
      (f := idx) (fun h _ => Finset.mem_univ _)
    simpa using h1
  calc L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L => idx h = ℓ).card := hsum
    _ ≤ ∑ _ℓ : Fin d, (Finset.univ.filter fun h : Fin L => idx h = ℓ₀).card :=
      Finset.sum_le_sum fun ℓ hℓ => hmax ℓ hℓ
    _ = d * (Finset.univ.filter fun h : Fin L => idx h = ℓ₀).card := by
      simp [Finset.sum_const]

lemma matrix_rank_add_le {M N F : Type*} [Fintype M] [Fintype N] [Field F]
    (A B : Matrix M N F) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [Matrix.rank]
  have hadd : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x i
    simp
  rw [hadd]
  have hrange : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self A.mulVecLin x)
      (LinearMap.mem_range_self B.mulVecLin x)
  have hle := Submodule.finrank_mono hrange
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

lemma matrix_rank_sum_le {ι M N F : Type*} [Fintype M] [Fintype N] [Field F]
    (s : Finset ι) (A : ι → Matrix M N F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (A a) (∑ i ∈ s, A i)).trans (Nat.add_le_add_left ih _)

lemma matrix_rank_neg {M N F : Type*} [Fintype M] [Fintype N] [Field F]
    (A : Matrix M N F) : (-A).rank = A.rank := by
  rw [show -A = (-1 : F) • A by simp]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))

lemma matrix_rank_smul_le {M N F : Type*} [Fintype M] [Fintype N] [Field F]
    (c : F) (A : Matrix M N F) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

lemma card_sub_one_le_rank_offDiagOnes {H F : Type*} [Field F] [Fintype H] [DecidableEq H]
    {P : Matrix H H F} (hP : ∀ h t : H, P h t = if h = t then 0 else 1) :
    Fintype.card H - 1 ≤ P.rank := by
  let J : Matrix H H F := Matrix.vecMulVec (fun _ => 1) (fun _ => 1)
  have hI : (1 : Matrix H H F) = J + (-P) := by
    ext h t
    by_cases hht : h = t
    · subst hht; simp [J, Matrix.vecMulVec_apply, hP]
    · simp [J, Matrix.vecMulVec_apply, hP, hht]
  have hrank_one : (1 : Matrix H H F).rank = Fintype.card H := Matrix.rank_one
  have hJ_rank : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hadd : (1 : Matrix H H F).rank ≤ J.rank + (-P).rank := by
    rw [hI]
    exact matrix_rank_add_le J (-P)
  rw [hrank_one, matrix_rank_neg] at hadd
  omega

lemma sum_eq_count_beta_add_sub_alpha {ι R : Type*} [AddCommMonoid R]
    (S : Finset ι) (f : ι → R) (α β : R) [DecidablePred fun j => f j = β]
    (hmem : ∀ j ∈ S, f j = α ∨ f j = β) :
    (∑ j ∈ S, f j) =
      (S.filter fun j => f j = β).card • β +
        (S.card - (S.filter fun j => f j = β).card) • α := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => f j = β)]
  congr 1
  · trans (∑ _j ∈ S.filter (fun j => f j = β), β)
    · refine Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
    · rw [Finset.sum_const]
  · trans (∑ _j ∈ S.filter (fun j => ¬ f j = β), α)
    · refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjnot⟩
      rcases hmem j hjS with hα | hβ
      · exact hα
      · exact False.elim (hjnot hβ)
    · rw [Finset.sum_const]
      congr 1
      have hcard := Finset.card_filter_add_card_filter_not (fun j => f j = β) (s := S)
      omega

lemma alpha_ne_zero_of_res {m p q a b : ℕ} {α β : ZMod m}
    (hRes : MatchVec3.ResidueStructure m p q a b α β) : α ≠ 0 := by
  intro h0
  apply hRes.α_not_dvd
  rw [h0, ZMod.val_zero]
  exact dvd_zero _

lemma beta_ne_zero_of_res {m p q a b : ℕ} {α β : ZMod m}
    (hRes : MatchVec3.ResidueStructure m p q a b α β) : β ≠ 0 := by
  intro h0
  apply hRes.β_not_dvd
  rw [h0, ZMod.val_zero]
  exact dvd_zero _

-- Base case `n = 1` for `matching_number_bound`
lemma matching_number_bound_n1 {m p q a b K : ℕ}
    {α β : ZMod m} {U V : Fin K → Fin 1 → ZMod m}
    (hRes : MatchVec3.ResidueStructure m p q a b α β)
    (hMVF : MatchVec3.IsMVFamily U V) (hOff : MatchVec3.OffDiagIn U V α β)
    {L : ℕ} (hL : 1 ≤ L) (x : Fin 1 → ZMod m) :
    localMatchingNumber (MatchVec3.fiber U L x) ≤ 1 := by
  unfold localMatchingNumber
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  rw [Finset.card_le_one]
  intro A hA B hB
  by_contra hne
  have hdisj : Disjoint A B := hM.2 A hA B hB hne
  have hAF := hM.1 hA
  have hBF := hM.1 hB
  simp only [MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and] at hAF hBF
  have hm_pos : 0 < m := by
    rw [hRes.m_eq]
    exact Nat.mul_pos (pow_pos hRes.p_prime.pos a) (pow_pos hRes.q_prime.pos b)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hpa_dvd_m : p ^ a ∣ m := ⟨q ^ b, hRes.m_eq⟩
  -- Every `i ∈ A ∪ B` has `U i 0 ≠ 0` since `(A ∪ B).card ≥ 2`
  have hU_ne : ∀ i ∈ A ∪ B, (U i 0).val ≠ 0 := by
    intro i hi h0
    have hAB_card : 2 ≤ (A ∪ B).card := by
      rw [Finset.card_union_of_disjoint hdisj, hAF.1, hBF.1]
      omega
    have hex : ∃ j ∈ A ∪ B, j ≠ i := by
      by_contra hall
      push Not at hall
      have hsub : A ∪ B ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hall j hj)
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton i).le
      omega
    obtain ⟨j, _, hji⟩ := hex
    have hdot : U i ⬝ᵥ V j = 0 := by
      simp [dotProduct, show (U i 0) = 0 from by
        have := congr_arg (Nat.cast (R := ZMod m)) h0
        simpa using this]
    exact hMVF.2 i j hji.symm hdot
  -- Maximize / find minimal `k` such that `∃ i ∈ A ∪ B, ¬ p ^ (k + 1) ∣ (U i 0).val`
  have hex_k : ∃ k : ℕ, ∃ i ∈ A ∪ B, ¬ p ^ (k + 1) ∣ (U i 0).val := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hAF.1]; omega)
    have hiAB : i ∈ A ∪ B := Finset.mem_union_left B hi
    refine ⟨(U i 0).val, i, hiAB, ?_⟩
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (hU_ne i hiAB)) hdvd
    have hlt : (U i 0).val + 1 < p ^ ((U i 0).val + 1) := by
      have : (U i 0).val + 1 < 2 ^ ((U i 0).val + 1) := Nat.lt_pow_self (by norm_num)
      exact this.trans_le (Nat.pow_le_pow_left hRes.p_prime.two_le _)
    omega
  let k := Nat.find hex_k
  have hk_spec : ∃ i ∈ A ∪ B, ¬ p ^ (k + 1) ∣ (U i 0).val := Nat.find_spec hex_k
  have hk_min : ∀ j ∈ A ∪ B, p ^ k ∣ (U j 0).val := by
    intro j hj
    cases hk_eq : k with
    | zero => simp
    | succ k' =>
      by_contra hndvd
      have hk_lt : k' < Nat.find hex_k := by
        change k' < k
        rw [hk_eq]
        exact Nat.lt_succ_self k'
      exact Nat.find_min hex_k hk_lt ⟨j, hj, hndvd⟩
  obtain ⟨i₀, hi₀AB, hi₀_ndvd⟩ := hk_spec
  have hVi₀ : p ^ (a - k) ∣ (V i₀ 0).val := by
    have hdiag : p ^ a ∣ (U i₀ 0).val * (V i₀ 0).val := by
      have h0 : ((U i₀ 0).val * (V i₀ 0).val : ZMod m) = 0 := by
        simpa [dotProduct] using hMVF.1 i₀
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      exact hpa_dvd_m.trans h0
    by_cases hak : a ≤ k
    · have : a - k = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd _
    · obtain ⟨u, hu⟩ := hk_min i₀ hi₀AB
      have hnu : ¬ p ∣ u := by
        intro hpu
        apply hi₀_ndvd
        obtain ⟨w, hw⟩ := hpu
        refine ⟨w, ?_⟩
        rw [hu, hw, ← mul_assoc, ← pow_succ]
      have hpa_eq : p ^ a = p ^ k * p ^ (a - k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpa_eq, hu, mul_assoc] at hdiag
      have hmul : p ^ (a - k) ∣ u * (V i₀ 0).val :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hRes.p_prime.pos k)).mp hdiag
      have hcop : Nat.Coprime (p ^ (a - k)) u :=
        (hRes.p_prime.coprime_iff_not_dvd.mpr hnu).pow_left (a - k)
      exact hcop.dvd_of_dvd_mul_left hmul
  have hne_beta : ∀ j ∈ A ∪ B, U j ⬝ᵥ V i₀ ≠ β := by
    intro j hj hβ
    have hpa_mul : p ^ a ∣ (U j 0).val * (V i₀ 0).val := by
      have hd1 : p ^ k * p ^ (a - k) ∣ (U j 0).val * (V i₀ 0).val :=
        Nat.mul_dvd_mul (hk_min j hj) hVi₀
      have hdiv : p ^ a ∣ p ^ k * p ^ (a - k) := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow p (by omega)
      exact hdiv.trans hd1
    have hcast : (((U j 0).val * (V i₀ 0).val : ℕ) : ZMod m) = (β.val : ZMod m) := by
      simpa [dotProduct] using hβ
    rw [ZMod.natCast_eq_natCast_iff] at hcast
    have hmod : (U j 0).val * (V i₀ 0).val ≡ β.val [MOD p ^ a] := hcast.of_dvd hpa_dvd_m
    exact hRes.β_not_dvd ((Nat.dvd_iff_mod_eq_zero).mpr (by rw [← hmod, Nat.mod_eq_zero_of_dvd hpa_mul]))
  have h_all_alpha : ∀ j ∈ A ∪ B, j ≠ i₀ → U j ⬝ᵥ V i₀ = α := by
    intro j hj hji₀
    rcases hOff j i₀ hji₀ with hα | hβ
    · exact hα
    · exact False.elim (hne_beta j hj hβ)
  have hcalc : ∀ (S : Finset (Fin K)) (hS_card : S.card = L) (hS_sum : ∑ j ∈ S, U j = x)
      (hS_sub : S ⊆ A ∪ B),
      x ⬝ᵥ V i₀ = if i₀ ∈ S then (L - 1) • α else L • α := by
    intro S hS_card hS_sum hS_sub
    have hdot : x ⬝ᵥ V i₀ = ∑ j ∈ S, U j ⬝ᵥ V i₀ := by
      rw [← hS_sum]
      simp [dotProduct, Finset.sum_mul]
    rw [hdot]
    by_cases hiS : i₀ ∈ S
    · rw [if_pos hiS, ← Finset.add_sum_erase S _ hiS, hMVF.1 i₀, zero_add]
      have hconst : ∑ j ∈ S.erase i₀, U j ⬝ᵥ V i₀ = ∑ _j ∈ S.erase i₀, α :=
        Finset.sum_congr rfl fun j hj =>
          h_all_alpha j (hS_sub (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hiS, hS_card]
    · rw [if_neg hiS]
      have hconst : ∑ j ∈ S, U j ⬝ᵥ V i₀ = ∑ _j ∈ S, α :=
        Finset.sum_congr rfl fun j hj =>
          h_all_alpha j (hS_sub hj) (fun hji => hiS (hji ▸ hj))
      rw [hconst, Finset.sum_const, hS_card]
  have hA_eq := hcalc A hAF.1 hAF.2 Finset.subset_union_left
  have hB_eq := hcalc B hBF.1 hBF.2 Finset.subset_union_right
  have hα0 : α = 0 := by
    rcases Finset.mem_union.mp hi₀AB with hiA | hiB
    · have hiB : i₀ ∉ B := Finset.disjoint_left.mp hdisj hiA
      rw [if_pos hiA] at hA_eq
      rw [if_neg hiB] at hB_eq
      have heq : (L - 1) • α + α = L • α := by
        conv_rhs => rw [← Nat.sub_add_cancel hL]
        rw [add_nsmul, one_nsmul]
      have h1 : (L - 1) • α = L • α := hA_eq.symm.trans hB_eq
      rw [← h1] at heq
      exact add_left_cancel (heq.trans (add_zero ((L - 1) • α)).symm)
    · have hiA : i₀ ∉ A := Finset.disjoint_right.mp hdisj hiB
      rw [if_neg hiA] at hA_eq
      rw [if_pos hiB] at hB_eq
      have heq : (L - 1) • α + α = L • α := by
        conv_rhs => rw [← Nat.sub_add_cancel hL]
        rw [add_nsmul, one_nsmul]
      have h1 : L • α = (L - 1) • α := hA_eq.symm.trans hB_eq
      rw [h1] at heq
      exact add_left_cancel (heq.trans (add_zero ((L - 1) • α)).symm)
  exact alpha_ne_zero_of_res hRes hα0

-- General `n ≥ 2` case for `matching_number_bound`
lemma matching_number_bound_n_ge_2 (m p q a b : ℕ) :
    ∃ C : ℕ, ∀ (n K : ℕ), 2 ≤ n →
      ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
      MatchVec3.ResidueStructure m p q a b α β →
      MatchVec3.IsMVFamily U V →
      MatchVec3.OffDiagIn U V α β →
      ∀ (L : ℕ) (x : Fin n → ZMod m), 1 ≤ L →
        localMatchingNumber (MatchVec3.fiber U L x) ≤ n ^ (C * L) := by
  obtain ⟨d, hd⟩ := lemma_4_1 m p q a b
  refine ⟨d + 4, fun n K hn α β U V hRes hMVF hOff L x hL => ?_⟩
  have : Fact p.Prime := ⟨hRes.p_prime⟩
  obtain ⟨Δ, R, Φ, Ψ, hΔ_beta, hΔ_zero, hR_le, hΔ_dot, htensor⟩ := hd n hn α β hRes
  unfold localMatchingNumber
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  let r := M.card
  by_cases hr0 : r = 0
  · change r ≤ n ^ ((d + 4) * L)
    rw [hr0]; exact Nat.zero_le _
  let eM : Fin r ≃ {A : Finset (Fin K) // A ∈ M} := (M.equivFin).symm
  let A : Fin r → Finset (Fin K) := fun h => (eM h).1
  have hA_mem : ∀ h : Fin r, A h ∈ MatchVec3.fiber U L x := fun h => hM.1 (eM h).2
  have hA_card : ∀ h : Fin r, (A h).card = L := fun h => by
    have := hA_mem h
    simp only [MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard] at this
    exact this.1.2
  have hA_sum : ∀ h : Fin r, ∑ j ∈ A h, U j = x := fun h => by
    have := hA_mem h
    simp only [MatchVec3.fiber, Finset.mem_filter] at this
    exact this.2
  have hA_disj : ∀ h t : Fin r, h ≠ t → Disjoint (A h) (A t) := fun h t hht =>
    hM.2 (A h) (eM h).2 (A t) (eM t).2 (fun heq => hht (eM.injective (Subtype.ext heq)))
  have hA_ne : ∀ h : Fin r, (A h).Nonempty := fun h =>
    Finset.card_pos.mp (by rw [hA_card h]; omega)
  choose i_u hi_mem using fun h : Fin r => hA_ne h
  have hi_notMem : ∀ h t : Fin r, t ≠ h → i_u h ∉ A t := fun h t hth =>
    Finset.disjoint_right.mp (hA_disj t h hth) (hi_mem h)
  let betaCount (h t : Fin r) : ℕ := ((A t).filter fun j => U j ⬝ᵥ V (i_u h) = β).card
  have hℓ_lt : ∀ h : Fin r, betaCount h h < L := by
    intro h
    have hsub : ((A h).filter fun j => U j ⬝ᵥ V (i_u h) = β) ⊆ (A h).erase (i_u h) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjA, hjβ⟩
      refine Finset.mem_erase.mpr ⟨?_, hjA⟩
      intro hjeq; subst hjeq
      rw [hMVF.1] at hjβ
      exact beta_ne_zero_of_res hRes hjβ.symm
    have hle : betaCount h h ≤ (A h).card - 1 := by
      simpa [betaCount, Finset.card_erase_of_mem (hi_mem h)] using Finset.card_le_card hsub
    rw [hA_card h] at hle
    omega
  rcases exists_fiber_card_mul_ge hL (fun h : Fin r => (⟨betaCount h h, hℓ_lt h⟩ : Fin L)) with
    ⟨⟨ℓ, hℓ_L⟩, hr_le⟩
  let H_finset : Finset (Fin r) :=
    Finset.univ.filter fun h : Fin r => (⟨betaCount h h, hℓ_lt h⟩ : Fin L) = ⟨ℓ, hℓ_L⟩
  have hH_ell : ∀ h ∈ H_finset, betaCount h h = ℓ := fun h hh =>
    congrArg Fin.val (Finset.mem_filter.mp hh).2
  have hdiag_sum : ∀ h : Fin r,
      x ⬝ᵥ V (i_u h) = (betaCount h h) • β + (L - 1 - betaCount h h) • α := by
    intro h
    have hdot : x ⬝ᵥ V (i_u h) = ∑ j ∈ A h, U j ⬝ᵥ V (i_u h) := by
      rw [← hA_sum h]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hdot, ← Finset.sum_erase_add _ _ (hi_mem h), hMVF.1 (i_u h), add_zero]
    have hmem_erase : ∀ j ∈ (A h).erase (i_u h),
        U j ⬝ᵥ V (i_u h) = α ∨ U j ⬝ᵥ V (i_u h) = β := fun j hj =>
      hOff j (i_u h) (Finset.ne_of_mem_erase hj)
    have hfilter_eq : (((A h).erase (i_u h)).filter fun j => U j ⬝ᵥ V (i_u h) = β) =
        ((A h).filter fun j => U j ⬝ᵥ V (i_u h) = β) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hjA⟩, hjβ⟩ => ⟨hjA, hjβ⟩, fun ⟨hjA, hjβ⟩ => ⟨⟨?_, hjA⟩, hjβ⟩⟩
      intro hjeq; subst hjeq
      rw [hMVF.1] at hjβ
      exact beta_ne_zero_of_res hRes hjβ.symm
    rw [sum_eq_count_beta_add_sub_alpha ((A h).erase (i_u h))
      (fun j => U j ⬝ᵥ V (i_u h)) α β hmem_erase,
      hfilter_eq, Finset.card_erase_of_mem (hi_mem h), hA_card h]
  have hoff_sum : ∀ {h t : Fin r}, t ≠ h →
      x ⬝ᵥ V (i_u h) = (betaCount h t) • β + (L - betaCount h t) • α := by
    intro h t hth
    have hdot : x ⬝ᵥ V (i_u h) = ∑ j ∈ A t, U j ⬝ᵥ V (i_u h) := by
      rw [← hA_sum t]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hdot]
    have hmem_At : ∀ j ∈ A t, U j ⬝ᵥ V (i_u h) = α ∨ U j ⬝ᵥ V (i_u h) = β := fun j hj =>
      hOff j (i_u h) (fun hjeq => hi_notMem h t hth (hjeq ▸ hj))
    rw [sum_eq_count_beta_add_sub_alpha (A t) (fun j => U j ⬝ᵥ V (i_u h)) α β hmem_At,
      hA_card t]
  have hcount_ne_ell : ∀ {h t : Fin r}, h ∈ H_finset → t ≠ h → betaCount h t ≠ ℓ := by
    intro h t hh hth heq
    have h1 := hdiag_sum h
    have h2 := hoff_sum hth
    rw [hH_ell h hh] at h1
    rw [heq] at h2
    have h3 : ℓ • β + (L - ℓ) • α = ℓ • β + (L - 1 - ℓ) • α := h2.symm.trans h1
    have h4 : (L - ℓ) • α = (L - 1 - ℓ) • α := add_left_cancel h3
    have hsub_eq : L - ℓ = (L - 1 - ℓ) + 1 := by omega
    rw [hsub_eq, add_nsmul, one_nsmul] at h4
    have hα0 : α = 0 := add_left_cancel (h4.trans (add_zero ((L - 1 - ℓ) • α)).symm)
    exact alpha_ne_zero_of_res hRes hα0
  let H := {h : Fin r // h ∈ H_finset}
  let enumAt (t : Fin r) : Fin L ≃ {j : Fin K // j ∈ A t} :=
    ((A t).equivFin.trans (Equiv.cast (congrArg Fin (hA_card t)))).symm
  let j_idx (t : H) (s : Fin L) : Fin K := (enumAt t.1 s).1
  let B (s : Fin L) (h t : H) : ZMod p := Δ (U (j_idx t s)) (V (i_u h.1))
  have hB_01 : ∀ s h t, B s h t = 0 ∨ B s h t = 1 := by
    intro s h t
    dsimp [B]
    by_cases hij : j_idx t s = i_u h.1
    · left
      apply hΔ_zero
      left
      rw [hij, hMVF.1]
    · rcases hOff (j_idx t s) (i_u h.1) hij with hα | hβ
      · left; exact hΔ_zero _ _ (Or.inr hα)
      · right; exact hΔ_beta _ _ hβ
  let S_ht (h t : H) : Finset (Fin L) :=
    Finset.univ.filter fun s : Fin L => U (j_idx t s) ⬝ᵥ V (i_u h.1) = β
  have hcard_S : ∀ h t : H, (S_ht h t).card = betaCount h.1 t.1 := fun h t => by
    dsimp [S_ht, betaCount]
    refine Finset.card_bij (fun (s : Fin L) _ => j_idx t s) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨(enumAt t.1 s).2, (Finset.mem_filter.mp hs).2⟩
    · intro s₁ _ s₂ _ heq
      exact (enumAt t.1).injective (Subtype.ext heq)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjA, hjβ⟩
      exact ⟨(enumAt t.1).symm ⟨j, hjA⟩, by simp [j_idx, hjβ], by simp [j_idx]⟩
  have hB_iff_mem : ∀ s h t, B s h t = if s ∈ S_ht h t then 1 else 0 := by
    intro s h t
    dsimp [B, S_ht]
    by_cases hmem : U (j_idx t s) ⬝ᵥ V (i_u h.1) = β
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_pos hmem]
      exact hΔ_beta _ _ hmem
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hmem]
      apply hΔ_zero
      by_cases hij : j_idx t s = i_u h.1
      · left; rw [hij, hMVF.1]
      · right
        rcases hOff (j_idx t s) (i_u h.1) hij with hα | hβ
        · exact hα
        · exact False.elim (hmem hβ)
  -- Define `P` via Boolean-cube indicator sum
  let L_mat (S : Finset (Fin L)) : Matrix H H (ZMod p) :=
    Matrix.of fun h t => ∏ s : Fin L, if s ∈ S then B s h t else 1 - B s h t
  let P : Matrix H H (ZMod p) :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card ≠ ℓ), L_mat S
  have hP_entries : ∀ h t : H, P h t = if h = t then 0 else 1 := by
    intro h t
    simp only [P, Matrix.sum_apply]
    have hL_val : ∀ S : Finset (Fin L), L_mat S h t = if S = S_ht h t then 1 else 0 := by
      intro S
      dsimp [L_mat]
      by_cases hS : S = S_ht h t
      · rw [if_pos hS]
        refine Finset.prod_eq_one fun s _ => ?_
        rw [hS, hB_iff_mem]
        split_ifs <;> simp
      · rw [if_neg hS]
        have hdiff : ∃ s : Fin L, (s ∈ S ∧ s ∉ S_ht h t) ∨ (s ∉ S ∧ s ∈ S_ht h t) := by
          by_contra hall
          push Not at hall
          apply hS
          ext s
          have := hall s
          tauto
        obtain ⟨s, hs⟩ := hdiff
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        rw [hB_iff_mem]
        rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> simp [hs1, hs2]
    simp_rw [hL_val]
    rw [Finset.sum_ite_eq']
    by_cases hht : h = t
    · subst hht
      simp [hH_ell h.1 h.2, hcard_S]
    · have hval_ne : t.1 ≠ h.1 := fun heq => hht (Subtype.ext heq.symm)
      have hne_ell : betaCount h.1 t.1 ≠ ℓ := hcount_ne_ell h.2 hval_ne
      simp [hht, hne_ell, hcard_S]
  have hP_lower : Fintype.card H - 1 ≤ P.rank :=
    card_sub_one_le_rank_offDiagOnes hP_entries
  -- Upper bound `P.rank` by expanding each `L_mat S` into subset products
  let M_prod (W : Finset (Fin L)) : Matrix H H (ZMod p) :=
    Matrix.of fun h t => ∏ s ∈ W, B s h t
  have hM_rank : ∀ W : Finset (Fin L), (M_prod W).rank ≤ n ^ (d * L) := by
    intro W
    by_cases hW : W.card = 0
    · rw [Finset.card_eq_zero.mp hW]
      have h1 : M_prod ∅ = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
        ext h t; simp [M_prod, Matrix.vecMulVec_apply]
      rw [h1]
      exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by omega))
    · have hW_pos : 1 ≤ W.card := by omega
      let eW : Fin W.card ≃ {s : Fin L // s ∈ W} := W.equivFin.symm
      let xW : Fin W.card → H → Fin n → ZMod m := fun ℓ' t => U (j_idx t (eW ℓ').1)
      let yW : Fin W.card → H → Fin n → ZMod m := fun _ h => V (i_u h.1)
      have hMW_eq : (M_prod W)ᵀ = (Matrix.of fun t h => ∏ ℓ' : Fin W.card, Δ (xW ℓ' t) (yW ℓ' h)) := by
        ext t h
        simp only [Matrix.transpose_apply, M_prod, Matrix.of_apply, B, xW, yW]
        symm
        refine Finset.prod_bij (fun ℓ' _ => (eW ℓ').1) (fun ℓ' _ => (eW ℓ').2)
          (fun _ _ _ _ heq => eW.injective (Subtype.ext heq))
          (fun s hs => ⟨eW.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      have hrank_bound := (htensor W.card hW_pos).2.2 H H xW yW
      rw [← hMW_eq, Matrix.rank_transpose] at hrank_bound
      refine hrank_bound.trans (Nat.pow_le_pow_right (by omega) ?_)
      have hcard_le : W.card ≤ L := by simpa using Finset.card_le_univ W
      exact Nat.mul_le_mul_left d hcard_le
  have hL_mat_eq : ∀ S : Finset (Fin L),
      L_mat S = ∑ T ∈ Sᶜ.powerset, ((-1 : ZMod p) ^ T.card) • M_prod (S ∪ T) := by
    intro S
    ext h t
    simp only [L_mat, M_prod, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsplit : (∏ s : Fin L, if s ∈ S then B s h t else 1 - B s h t) =
        (∏ s ∈ S, B s h t) * (∏ s ∈ Sᶜ, ((-B s h t) + 1)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun s hs => by simp [hs]
      · refine Finset.prod_congr rfl fun s hs => by
          have hs' : s ∉ S := by simpa using hs
          simp [hs', sub_eq_add_neg, add_comm]
    rw [hsplit, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ Sᶜ := Finset.mem_powerset.mp hT
    have hdisjST : Disjoint S T := Finset.disjoint_left.mpr fun s hs ht =>
      (Finset.mem_compl.mp (hTS ht)) hs
    have hneg_prod : (∏ i ∈ T, (-B i h t)) = (-1 : ZMod p) ^ T.card * ∏ i ∈ T, B i h t := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    simp only [Finset.prod_const_one, mul_one, hneg_prod]
    calc (∏ s ∈ S, B s h t) * ((-1 : ZMod p) ^ T.card * ∏ i ∈ T, B i h t)
        = (-1 : ZMod p) ^ T.card * ((∏ s ∈ S, B s h t) * ∏ i ∈ T, B i h t) := by ring
      _ = (-1 : ZMod p) ^ T.card * ∏ s ∈ S ∪ T, B s h t := by
          rw [Finset.prod_union hdisjST]
  have hL_rank : ∀ S : Finset (Fin L), (L_mat S).rank ≤ 2 ^ L * n ^ (d * L) := by
    intro S
    rw [hL_mat_eq S]
    refine (matrix_rank_sum_le Sᶜ.powerset _).trans ?_
    calc ∑ T ∈ Sᶜ.powerset, (((-1 : ZMod p) ^ T.card) • M_prod (S ∪ T)).rank
        ≤ ∑ T ∈ Sᶜ.powerset, (M_prod (S ∪ T)).rank :=
          Finset.sum_le_sum fun T _ => matrix_rank_smul_le _ _
      _ ≤ ∑ _T ∈ Sᶜ.powerset, n ^ (d * L) :=
          Finset.sum_le_sum fun T _ => hM_rank (S ∪ T)
      _ = Sᶜ.powerset.card * n ^ (d * L) := by simp
      _ ≤ 2 ^ L * n ^ (d * L) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.card_powerset]
          exact Nat.pow_le_pow_right (by norm_num) (by simpa using Finset.card_le_univ Sᶜ)
  have hP_upper : P.rank ≤ n ^ ((d + 2) * L) := by
    refine (matrix_rank_sum_le _ _).trans ?_
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card ≠ ℓ), (L_mat S).rank
        ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card ≠ ℓ),
            2 ^ L * n ^ (d * L) := Finset.sum_le_sum fun S _ => hL_rank S
      _ = (Finset.univ.filter (fun S : Finset (Fin L) => S.card ≠ ℓ)).card *
            (2 ^ L * n ^ (d * L)) := by simp
      _ ≤ 2 ^ L * (2 ^ L * n ^ (d * L)) := by
          refine Nat.mul_le_mul_right _ ?_
          calc (Finset.univ.filter (fun S : Finset (Fin L) => S.card ≠ ℓ)).card
              ≤ (Finset.univ : Finset (Finset (Fin L))).card := Finset.card_filter_le _ _
            _ = 2 ^ L := by simp
      _ = (2 ^ 2) ^ L * n ^ (d * L) := by
          rw [← mul_assoc, ← mul_pow, show 2 * 2 = 2 ^ 2 by norm_num]
      _ ≤ n ^ (2 * L) * n ^ (d * L) := by
          refine Nat.mul_le_mul_right _ ?_
          calc (2 ^ 2) ^ L ≤ (n ^ 2) ^ L := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn 2) L
            _ = n ^ (2 * L) := (pow_mul n 2 L).symm
      _ = n ^ ((d + 2) * L) := by
          rw [← pow_add]
          congr 1
          ring
  have hH_card_le : H_finset.card ≤ n ^ ((d + 2) * L) + 1 := by
    have h1 : Fintype.card H - 1 ≤ n ^ ((d + 2) * L) := hP_lower.trans hP_upper
    rw [Fintype.card_coe] at h1
    omega
  have hr_bound : r ≤ L * (n ^ ((d + 2) * L) + 1) :=
    hr_le.trans (Nat.mul_le_mul_left L hH_card_le)
  have hL_le_pow : L ≤ n ^ L := (Nat.lt_pow_self (by omega : 1 < n)).le
  have hpow_pos : 1 ≤ n ^ ((d + 2) * L) := Nat.one_le_pow _ _ (by omega)
  have hadd_le : n ^ ((d + 2) * L) + 1 ≤ n ^ L * n ^ ((d + 2) * L) := by
    calc n ^ ((d + 2) * L) + 1
        ≤ n ^ ((d + 2) * L) + n ^ ((d + 2) * L) := Nat.add_le_add_left hpow_pos _
      _ = 2 * n ^ ((d + 2) * L) := by ring
      _ ≤ n ^ L * n ^ ((d + 2) * L) := by
          refine Nat.mul_le_mul_right _ ?_
          calc 2 ≤ n := hn
            _ = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ L := Nat.pow_le_pow_right (by omega) hL
  calc r ≤ L * (n ^ ((d + 2) * L) + 1) := hr_bound
    _ ≤ n ^ L * (n ^ L * n ^ ((d + 2) * L)) := Nat.mul_le_mul hL_le_pow hadd_le
    _ = n ^ ((d + 4) * L) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

theorem matching_number_bound (m p q a b : ℕ) : ∃ C : ℕ, ∀ (n K : ℕ), 1 ≤ n →
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    MatchVec3.ResidueStructure m p q a b α β →
    MatchVec3.IsMVFamily U V →
    MatchVec3.OffDiagIn U V α β →
    ∀ (L : ℕ) (x : Fin n → ZMod m), 1 ≤ L →
      localMatchingNumber (MatchVec3.fiber U L x) ≤ n ^ (C * L) := by
  obtain ⟨C, hC⟩ := matching_number_bound_n_ge_2 m p q a b
  refine ⟨C, fun n K hn α β U V hRes hMVF hOff L x hL => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simpa using matching_number_bound_n1 hRes hMVF hOff hL x
  · exact hC n K (by omega) α β U V hRes hMVF hOff L x hL

-- Recurrence for `1 ≤ n` and `1 ≤ L`
lemma fiber_recurrence_pos (m p q a b : ℕ) : ∃ C : ℕ, ∀ (n K : ℕ), 1 ≤ n →
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    MatchVec3.ResidueStructure m p q a b α β →
    MatchVec3.IsMVFamily U V →
    MatchVec3.OffDiagIn U V α β →
    ∀ L : ℕ, 1 ≤ L →
      MatchVec3.fiberMax U L ≤ L * n ^ (C * L) * MatchVec3.fiberMax U (L - 1) := by
  obtain ⟨C, hC⟩ := matching_number_bound m p q a b
  refine ⟨C, fun n K hn α β U V hRes hMVF hOff L hL => ?_⟩
  unfold MatchVec3.fiberMax
  refine Finset.sup_le fun A0 _ => ?_
  let x : Fin n → ZMod m := ∑ i ∈ A0, U i
  let F := MatchVec3.fiber U L x
  have hsub_disj := Finset.exists_max_image
    (F.powerset.filter fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    Finset.card ⟨∅, by simp⟩
  obtain ⟨M, hM_mem, hM_max⟩ := hsub_disj
  have hM_sub : M ⊆ F := (Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1)
  have hM_disj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hM_mem).2
  have hM_card : M.card ≤ n ^ (C * L) := by
    calc M.card ≤ localMatchingNumber F :=
          Finset.le_sup (f := Finset.card) hM_mem
      _ ≤ n ^ (C * L) := hC n K hn α β U V hRes hMVF hOff L x hL
  let W : Finset (Fin K) := M.biUnion id
  have hW_card : W.card ≤ L * M.card := by
    calc W.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
      _ = ∑ _A ∈ M, L := Finset.sum_congr rfl fun A hA => by
          have := hM_sub hA
          simp only [F, MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard] at this
          exact this.1.2
      _ = M.card * L := by simp
      _ = L * M.card := mul_comm _ _
  have hF_cover : F ⊆ W.biUnion (fun i => F.filter (fun B => i ∈ B)) := by
    intro B hB
    have hB_int : ∃ A ∈ M, ¬ Disjoint A B := by
      by_contra hnone
      push Not at hnone
      by_cases hBM : B ∈ M
      · have hB_card : B.card = L := by
          simp only [F, MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard] at hB
          exact hB.1.2
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
        obtain ⟨z, hz⟩ := hB_ne
        exact Finset.disjoint_left.mp (hnone B hBM) hz hz
      · let M' := insert B M
        have hM'_mem : M' ∈ F.powerset.filter (fun M => ∀ A ∈ M, ∀ C ∈ M, A ≠ C → Disjoint A C) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hB, hM_sub⟩, ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXM <;>
            rcases Finset.mem_insert.mp hY with rfl | hYM
          · exact False.elim (hXY rfl)
          · exact (hnone Y hYM).symm
          · exact hnone X hXM
          · exact hM_disj X hXM Y hYM hXY
        have hle := hM_max M' hM'_mem
        rw [Finset.card_insert_of_notMem hBM] at hle
        omega
    obtain ⟨A, hAM, hnotDisj⟩ := hB_int
    obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hnotDisj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_biUnion.mpr ⟨A, hAM, hiA⟩,
      Finset.mem_filter.mpr ⟨hB, hiB⟩⟩
  have hfiber_i : ∀ i : Fin K,
      (F.filter (fun B => i ∈ B)).card ≤
        (Finset.powersetCard (L - 1) (Finset.univ : Finset (Fin K))).sup fun A =>
          (MatchVec3.fiber U (L - 1) (∑ j ∈ A, U j)).card := by
    intro i
    by_cases hne : (F.filter (fun B => i ∈ B)).Nonempty
    · obtain ⟨B₀, hB₀⟩ := hne
      rcases Finset.mem_filter.mp hB₀ with ⟨hB₀F, hiB₀⟩
      have hB₀_mem := Finset.mem_filter.mp hB₀F
      have hB₀_card : B₀.card = L := (Finset.mem_powersetCard.mp hB₀_mem.1).2
      have hB₀_sum : ∑ j ∈ B₀, U j = x := hB₀_mem.2
      let B₀' := B₀.erase i
      have hB₀'_card : B₀'.card = L - 1 := by
        rw [Finset.card_erase_of_mem hiB₀, hB₀_card]
      have hB₀'_mem : B₀' ∈ Finset.powersetCard (L - 1) (Finset.univ : Finset (Fin K)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀'_card⟩
      have hB₀'_sum : ∑ j ∈ B₀', U j = x - U i := by
        have hadd := Finset.add_sum_erase B₀ U hiB₀
        rw [hB₀_sum] at hadd
        exact eq_sub_of_add_eq' hadd
      have hle_fiber : (F.filter (fun B => i ∈ B)).card ≤
          (MatchVec3.fiber U (L - 1) (∑ j ∈ B₀', U j)).card := by
        refine Finset.card_le_card_of_injOn (fun B => B.erase i) ?_ ?_
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBF, hiB⟩
          have hB_mem := Finset.mem_filter.mp hBF
          have hB_card : B.card = L := (Finset.mem_powersetCard.mp hB_mem.1).2
          have hB_sum : ∑ j ∈ B, U j = x := hB_mem.2
          rw [Finset.mem_coe, MatchVec3.fiber, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hiB, hB_card]⟩, ?_⟩
          rw [hB₀'_sum]
          have hadd := Finset.add_sum_erase B U hiB
          rw [hB_sum] at hadd
          exact eq_sub_of_add_eq' hadd
        · intro B₁ hB₁ B₂ hB₂ heq
          dsimp only at heq
          have hi₁ : i ∈ B₁ := (Finset.mem_filter.mp hB₁).2
          have hi₂ : i ∈ B₂ := (Finset.mem_filter.mp hB₂).2
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
      exact hle_fiber.trans
        (Finset.le_sup (f := fun A => (MatchVec3.fiber U (L - 1) (∑ j ∈ A, U j)).card) hB₀'_mem)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc F.card ≤ (W.biUnion (fun i => F.filter (fun B => i ∈ B))).card :=
        Finset.card_le_card hF_cover
    _ ≤ ∑ i ∈ W, (F.filter (fun B => i ∈ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ W, MatchVec3.fiberMax U (L - 1) :=
        Finset.sum_le_sum fun i _ => hfiber_i i
    _ = W.card * MatchVec3.fiberMax U (L - 1) := by simp
    _ ≤ (L * M.card) * MatchVec3.fiberMax U (L - 1) :=
        Nat.mul_le_mul_right _ hW_card
    _ ≤ (L * n ^ (C * L)) * MatchVec3.fiberMax U (L - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hM_card)

theorem fiber_recurrence (m p q a b : ℕ) : ∃ C : ℕ, ∀ (n K : ℕ),
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    MatchVec3.ResidueStructure m p q a b α β →
    MatchVec3.IsMVFamily U V →
    MatchVec3.OffDiagIn U V α β →
    ∀ L : ℕ, q < L →
      MatchVec3.fiberMax U L ≤ L * n ^ (C * L) * MatchVec3.fiberMax U (L - 1) := by
  obtain ⟨C, hC⟩ := fiber_recurrence_pos m p q a b
  refine ⟨C, fun n K α β U V hRes hMVF hOff L hL => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hK_le : K ≤ 1 := by
      by_contra hK
      have h0 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp
      have hU0 : U ⟨0, by omega⟩ = U ⟨1, by omega⟩ := funext fun j => Fin.elim0 j
      exact h0 (isMVFamily_injective_left hMVF hU0)
    have hq2 : 2 ≤ q := hRes.q_prime.two_le
    have hKL : K < L := by omega
    have hpow_empty : Finset.powersetCard L (Finset.univ : Finset (Fin K)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun A hA => by
        have := Finset.card_le_univ A
        rw [(Finset.mem_powersetCard.mp hA).2, Fintype.card_fin] at this
        omega
    have h0 : MatchVec3.fiberMax U L = 0 := by
      simp [MatchVec3.fiberMax, hpow_empty]
    rw [h0]
    exact Nat.zero_le _
  · exact hC n K (by omega) α β U V hRes hMVF hOff L (by have := hRes.q_prime.two_le; omega)

theorem theorem_5_2 (m p q a b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n K : ℕ), 1 ≤ n →
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    MatchVec3.ResidueStructure m p q a b α β →
    MatchVec3.IsMVFamily U V →
    MatchVec3.OffDiagIn U V α β →
    ∀ L : ℕ, q ≤ L →
      (MatchVec3.fiberMax U L : ℝ) ≤ Real.exp (C * (L ^ 2 * Real.log n + L * Real.log L)) := by
  obtain ⟨C₁, hC₁⟩ := fiber_recurrence_pos m p q a b
  refine ⟨max (C₁ : ℝ) 1, by positivity, fun n K hn α β U V hRes hMVF hOff L hL => ?_⟩
  have hbound : ∀ d : ℕ, 1 ≤ d →
      MatchVec3.fiberMax U d ≤ d ^ d * n ^ (C₁ * d ^ 2) := by
    intro d hd
    induction d with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        calc MatchVec3.fiberMax U 1 ≤ 1 := fiberMax_one_le hMVF
          _ ≤ 1 ^ 1 * n ^ (C₁ * 1 ^ 2) := by
              have := Nat.one_le_pow (C₁ * 1 ^ 2) n (by omega)
              simpa using this
      · have hk1 : 1 ≤ k := by omega
        have hstep := hC₁ n K hn α β U V hRes hMVF hOff (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        have hrec := hstep.trans (Nat.mul_le_mul_left _ (ih hk1))
        have hpow_k : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
        have hpow_n : n ^ (C₁ * (k + 1)) * n ^ (C₁ * k ^ 2) ≤ n ^ (C₁ * (k + 1) ^ 2) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right hn
          have hexp : C₁ * (k + 1) + C₁ * k ^ 2 ≤ C₁ * (k + 1) ^ 2 := by
            have : k + 1 + k ^ 2 ≤ (k + 1) ^ 2 := by nlinarith
            nlinarith
          exact hexp
        calc MatchVec3.fiberMax U (k + 1)
            ≤ (k + 1) * n ^ (C₁ * (k + 1)) * (k ^ k * n ^ (C₁ * k ^ 2)) := hrec
          _ = ((k + 1) * k ^ k) * (n ^ (C₁ * (k + 1)) * n ^ (C₁ * k ^ 2)) := by ring
          _ ≤ ((k + 1) * (k + 1) ^ k) * n ^ (C₁ * (k + 1) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow_k) hpow_n
          _ = (k + 1) ^ (k + 1) * n ^ (C₁ * (k + 1) ^ 2) := by rw [← pow_succ']
  have hL_pos : 1 ≤ L := le_trans (by have := hRes.q_prime.two_le; omega) hL
  have hnat := hbound L hL_pos
  have hreal : (MatchVec3.fiberMax U L : ℝ) ≤ (L : ℝ) ^ L * (n : ℝ) ^ (C₁ * L ^ 2) := by
    exact_mod_cast hnat
  have hL_real_pos : (0 : ℝ) < L := by positivity
  have hn_real_pos : (0 : ℝ) < n := by positivity
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_L : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL_pos)
  have hexp_eq : (L : ℝ) ^ L * (n : ℝ) ^ (C₁ * L ^ 2) =
      Real.exp ((L : ℝ) * Real.log L + (C₁ : ℝ) * (L : ℝ) ^ 2 * Real.log n) := by
    rw [Real.exp_add, ← Real.rpow_natCast (L : ℝ) L, ← Real.rpow_natCast (n : ℝ) (C₁ * L ^ 2),
      Real.rpow_def_of_pos hL_real_pos, Real.rpow_def_of_pos hn_real_pos]
    push_cast
    ring_nf
  refine hreal.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr ?_))
  have hC_ge_1 : (1 : ℝ) ≤ max (C₁ : ℝ) 1 := le_max_right _ _
  have hC_ge_C1 : (C₁ : ℝ) ≤ max (C₁ : ℝ) 1 := le_max_left _ _
  have h1 : (L : ℝ) * Real.log L ≤ max (C₁ : ℝ) 1 * ((L : ℝ) * Real.log L) :=
    le_mul_of_one_le_left (mul_nonneg hL_real_pos.le hlog_L) hC_ge_1
  have h2 : (C₁ : ℝ) * (L : ℝ) ^ 2 * Real.log n ≤ max (C₁ : ℝ) 1 * ((L : ℝ) ^ 2 * Real.log n) := by
    rw [mul_assoc (C₁ : ℝ)]
    exact mul_le_mul_of_nonneg_right hC_ge_C1 (mul_nonneg (sq_nonneg _) hlog_n)
  linarith

end MatchVec3Proof

theorem solution (m p q a b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n K : ℕ), 1 ≤ n →
    ∀ (α β : ZMod m) (U V : Fin K → Fin n → ZMod m),
    MatchVec3.ResidueStructure m p q a b α β →
    MatchVec3.IsMVFamily U V →
    MatchVec3.OffDiagIn U V α β →
    ∀ L : ℕ, q ≤ L →
      (MatchVec3.fiberMax U L : ℝ) ≤ Real.exp (C * (L ^ 2 * Real.log n + L * Real.log L)) :=
  MatchVec3Proof.theorem_5_2 m p q a b
