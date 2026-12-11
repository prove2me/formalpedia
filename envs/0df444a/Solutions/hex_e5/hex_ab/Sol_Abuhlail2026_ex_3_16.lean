-- Prove2me | solution 1 for Abuhlail2026.ex_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:19:46.429113+00:00
-- url     : https://prove2.me/submissions/397ae1a1-788f-4d9f-93a8-98dba1dfbd45

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane169bAbu

open Abuhlail2026

@[simp] theorem natW_add (a b : ℕ) : natW.add a b = a + b := rfl
@[simp] theorem natW_mul (a b : ℕ) : natW.mul a b = a * b := rfl

theorem zero_mem {m : Set ℕ} (hm : natW.IsIdeal m) : 0 ∈ m := by
  obtain ⟨a0, ha0⟩ := hm.1
  have h := (hm.2.2 0 a0 ha0).1
  simpa using h

theorem one_mem_imp_univ {m : Set ℕ} (hm : natW.IsIdeal m) (h1 : 1 ∈ m) :
    m = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  have h := (hm.2.2 n 1 h1).2
  simpa using h

theorem one_not_mem {m : Set ℕ} (hm : natW.IsIdeal m) (hne : m ≠ Set.univ) :
    (1 : ℕ) ∉ m := fun h1 => hne (one_mem_imp_univ hm h1)

/-- A proper subtractive ideal misses some `u ≥ 2`. -/
theorem exists_u {m : Set ℕ} (hmK : natW.IsKIdeal m) (hmne : m ≠ Set.univ) :
    ∃ u, 2 ≤ u ∧ u ∉ m := by
  by_contra hcon
  push_neg at hcon
  have h2 : 2 ∈ m := hcon 2 le_rfl
  have h3 : 3 ∈ m := hcon 3 (by norm_num)
  have h1 : (1 : ℕ) ∈ m := by
    apply hmK.2.2
    exact ⟨2, h2, 3, h3, rfl⟩
  exact one_not_mem hmK.1 hmne h1

/-- The enlarged ideal `{k*u + y | y ∈ m}`. -/
def enl (m : Set ℕ) (u : ℕ) : Set ℕ := {x | ∃ k y, y ∈ m ∧ x = k * u + y}

theorem enl_ideal {m : Set ℕ} (hm : natW.IsIdeal m) (u : ℕ) :
    natW.IsIdeal (enl m u) := by
  refine ⟨⟨u, 1, 0, zero_mem hm, by ring⟩, ?_, ?_⟩
  · rintro a ⟨ka, ya, hya, rfl⟩ b ⟨kb, yb, hyb, rfl⟩
    exact ⟨ka + kb, ya + yb, hm.2.1 ya hya yb hyb, by simp only [natW_add, natW_mul]; ring⟩
  · intro s a ha
    obtain ⟨k, y, hy, rfl⟩ := ha
    constructor
    · exact ⟨s * k, s * y, (hm.2.2 s y hy).1, by simp only [natW_add, natW_mul]; ring⟩
    · exact ⟨k * s, y * s, (hm.2.2 s y hy).2, by simp only [natW_add, natW_mul]; ring⟩

theorem enl_sup {m : Set ℕ} (u : ℕ) : m ⊆ enl m u := fun y hy =>
  ⟨0, y, hy, by simp⟩

theorem u_mem_enl {m : Set ℕ} (hm : natW.IsIdeal m) (u : ℕ) : u ∈ enl m u :=
  ⟨1, 0, zero_mem hm, by ring⟩

theorem one_not_mem_enl {m : Set ℕ} (hmK : natW.IsKIdeal m) (hmne : m ≠ Set.univ)
    {u : ℕ} (hu : 2 ≤ u) : (1 : ℕ) ∉ enl m u := by
  rintro ⟨k, y, hy, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.zero_mul, Nat.zero_add] at hk
    rw [← hk] at hy
    exact one_not_mem hmK.1 hmne hy
  · have hle : u ≤ k * u := by
      calc u = 1 * u := (Nat.one_mul u).symm
        _ ≤ k * u := Nat.mul_le_mul_right u hkpos
    omega

/-- No k-maximal ideal of `ℕ` is maximal. -/
theorem not_maximal_of_kmaximal {m : Set ℕ} (hm : natW.IsKMaximal m) :
    ¬ natW.IsMaximal m := by
  intro hmax
  obtain ⟨u, hu2, hu⟩ := exists_u hm.1 hm.2.1
  have hE := enl_ideal hm.1.1 u
  rcases hmax.2.2 (enl m u) hE (enl_sup u) with h | h
  · exact hu (h ▸ u_mem_enl hm.1.1 u)
  · exact one_not_mem_enl hm.1 hm.2.1 hu2 (h ▸ Set.mem_univ 1)

theorem ideal_P (p : ℕ) : natW.IsIdeal {n | p ∣ n} := by
  refine ⟨⟨0, dvd_zero p⟩, ?_, ?_⟩
  · intro a ha b hb
    exact dvd_add ha hb
  · intro s a ha
    exact ⟨dvd_mul_of_dvd_right ha s, dvd_mul_of_dvd_left ha s⟩

theorem subtractive_P (p : ℕ) : natW.IsSubtractive {n | p ∣ n} := by
  refine ⟨⟨0, dvd_zero p⟩, ?_⟩
  rintro s ⟨a, ha, a', ha', hs⟩
  have hs' : s + a = a' := hs
  rw [← hs'] at ha'
  have h2 : p ∣ s + a := ha'
  have h3 : p ∣ (s + a) - a := Nat.dvd_sub h2 ha
  simpa using h3

/-- If a subtractive ideal contains `pℕ` and any `n` prime to `p`, it contains `1`. -/
theorem one_mem_of_coprime {K : Set ℕ} (hK : natW.IsKIdeal K) (p : ℕ) (hp : p.Prime)
    {n : ℕ} (hnK : n ∈ K) (hpn : ¬ p ∣ n) (hsubK : p ∈ K) : (1 : ℕ) ∈ K := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpn
  obtain ⟨t, ht⟩ := ZMod.natCast_zmod_surjective (n : ZMod p)⁻¹
  have hcast : ((t * n : ℕ) : ZMod p) = 1 := by
    push_cast
    rw [ht, inv_mul_cancel₀ hn0]
  have hmod : t * n ≡ 1 [MOD p] := by
    have h := (ZMod.natCast_eq_natCast_iff (t * n) 1 p).mp (by exact_mod_cast hcast)
    exact h
  have h1mod : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  obtain ⟨s, hs⟩ : ∃ s, t * n = 1 + p * s := by
    refine ⟨(t * n) / p, ?_⟩
    have hdm := Nat.div_add_mod (t * n) p
    rw [Nat.ModEq] at hmod
    rw [h1mod] at hmod
    omega
  have hps : p * s ∈ K := by
    have hpK : p ∈ K := hsubK
    have h := (hK.1.2.2 s p hpK).2
    rwa [natW_mul] at h
  have htn : t * n ∈ K := by
    have h := (hK.1.2.2 t n hnK).1
    rwa [natW_mul] at h
  apply hK.2.2
  exact ⟨p * s, hps, t * n, htn, by show (1 + p * s : ℕ) = t * n; rw [hs]⟩

theorem kmax_P (p : ℕ) (hp : p.Prime) : natW.IsKMaximal {n | p ∣ n} := by
  have hproper : {n : ℕ | p ∣ n} ≠ Set.univ := by
    intro h
    have h1 : (1 : ℕ) ∈ {n : ℕ | p ∣ n} := by rw [h]; trivial
    exact hp.not_dvd_one h1
  refine ⟨⟨ideal_P p, subtractive_P p⟩, hproper, ?_⟩
  intro K hK hsub
  by_cases hall : ∀ n ∈ K, p ∣ n
  · left
    apply Set.Subset.antisymm _ hsub
    intro n hn
    exact hall n hn
  · push_neg at hall
    obtain ⟨n, hnK, hpn⟩ := hall
    have hpK : p ∈ K := hsub (dvd_refl p)
    have h1 : (1 : ℕ) ∈ K := one_mem_of_coprime hK p hp hnK hpn hpK
    exact Or.inr (one_mem_imp_univ hK.1 h1)

theorem ideal_T (p : ℕ) : natW.IsIdeal {n | n = 0 ∨ p ≤ n} := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_, ?_⟩
  · intro a ha b hb
    rcases ha with rfl | ha
    · simpa using hb
    · rcases hb with rfl | hb
      · simpa using Or.inr ha
      · exact Or.inr (by simp only [natW_add] at *; omega)
  · intro s a ha
    constructor
    · rcases ha with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · exact Or.inr (by have h2 := Nat.mul_le_mul_right a hs; simp only [natW_mul]; exact le_trans ha (by simpa using h2))
    · rcases ha with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · exact Or.inr (by have h2 := Nat.mul_le_mul_left a hs; simp only [natW_mul]; exact le_trans ha (by simpa using h2))

theorem proper_T (p : ℕ) (hp : p.Prime) : {n : ℕ | n = 0 ∨ p ≤ n} ≠ Set.univ := by
  intro h
  have h1 : (1 : ℕ) ∈ {n : ℕ | n = 0 ∨ p ≤ n} := by rw [h]; trivial
  rcases h1 with h1 | h1
  · norm_num at h1
  · have hpp : 2 ≤ p := hp.two_le; omega

theorem subClosure_T (p : ℕ) :
    natW.subClosure {n | n = 0 ∨ p ≤ n} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  exact ⟨p, Or.inr le_rfl, n + p, Or.inr (by omega), rfl⟩

theorem ex_3_16 (p : ℕ) (hp : p.Prime) :
    natW.IsKMaximal {n | p ∣ n} ∧ ¬ natW.IsMaximal {n | p ∣ n} ∧
      natW.IsIdeal {n | n = 0 ∨ p ≤ n} ∧ {n | n = 0 ∨ p ≤ n} ≠ Set.univ ∧
      natW.subClosure {n | n = 0 ∨ p ≤ n} = Set.univ ∧
      ∀ m, natW.IsKMaximal m → ¬ natW.IsMaximal m :=
  ⟨kmax_P p hp, fun h => not_maximal_of_kmaximal (kmax_P p hp) h, ideal_T p,
    proper_T p hp, subClosure_T p, fun m hm => not_maximal_of_kmaximal hm⟩

end Lane169bAbu

theorem solution (p : ℕ) (hp : p.Prime) :
    Abuhlail2026.natW.IsKMaximal {n | p ∣ n} ∧ ¬ Abuhlail2026.natW.IsMaximal {n | p ∣ n} ∧
      Abuhlail2026.natW.IsIdeal {n | n = 0 ∨ p ≤ n} ∧
      {n | n = 0 ∨ p ≤ n} ≠ Set.univ ∧
      Abuhlail2026.natW.subClosure {n | n = 0 ∨ p ≤ n} = Set.univ ∧
      ∀ m, Abuhlail2026.natW.IsKMaximal m → ¬ Abuhlail2026.natW.IsMaximal m :=
  Lane169bAbu.ex_3_16 p hp

