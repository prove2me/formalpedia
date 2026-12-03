-- Prove2me | solution 1 for FowlerLSQC.Shor.factor_extraction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:25.793735+00:00
-- url     : https://prove2.me/submissions/f6cd061a-7813-49cc-815f-726e37bfb11a

import Mathlib
import Definitions.hex_5a.hex_05.Def_FowlerLSQC_Shor_period

set_option autoImplicit false

open FowlerLSQC.Shor

private theorem proper_semiprime_divisor_p2m (p q d : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p * q) (hd1 : 1 < d) (hdlt : d < p * q) : d = p ∨ d = q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp_all

private theorem gcd_pair_semiprime_p2m (p q N a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) (ha : 0 < a) (hb : 0 < b) (haN : a < N) (hbN : b < N)
    (hab : N ∣ a * b) : ({Nat.gcd a N, Nat.gcd b N} : Finset ℕ) = {p, q} := by
  have hNpos : 0 < N := lt_trans ha haN
  have hga_lt : Nat.gcd a N < N := lt_of_le_of_lt (Nat.gcd_le_left N ha) haN
  have hgb_lt : Nat.gcd b N < N := lt_of_le_of_lt (Nat.gcd_le_left N hb) hbN
  have hga_ne : Nat.gcd a N ≠ 1 := by
    intro h
    have hcop : Nat.Coprime N a := (show Nat.Coprime a N from h).symm
    have hd : N ∣ b := hcop.dvd_of_dvd_mul_left hab
    exact (not_le_of_gt hbN) (Nat.le_of_dvd hb hd)
  have hgb_ne : Nat.gcd b N ≠ 1 := by
    intro h
    have hcop : Nat.Coprime N b := (show Nat.Coprime b N from h).symm
    have hd : N ∣ a := hcop.dvd_of_dvd_mul_right hab
    exact (not_le_of_gt haN) (Nat.le_of_dvd ha hd)
  have hga_pos := Nat.gcd_pos_of_pos_right a hNpos
  have hgb_pos := Nat.gcd_pos_of_pos_right b hNpos
  have hga_mem : Nat.gcd a N = p ∨ Nat.gcd a N = q :=
    proper_semiprime_divisor_p2m p q (Nat.gcd a N) hp hq
      (by simpa only [← hN] using Nat.gcd_dvd_right a N) (by omega)
      (by simpa only [← hN] using hga_lt)
  have hgb_mem : Nat.gcd b N = p ∨ Nat.gcd b N = q :=
    proper_semiprime_divisor_p2m p q (Nat.gcd b N) hp hq
      (by simpa only [← hN] using Nat.gcd_dvd_right b N) (by omega)
      (by simpa only [← hN] using hgb_lt)
  have hga_prime : (Nat.gcd a N).Prime := by
    rcases hga_mem with h | h
    · simpa only [h] using hp
    · simpa only [h] using hq
  have hgb_prime : (Nat.gcd b N).Prime := by
    rcases hgb_mem with h | h
    · simpa only [h] using hp
    · simpa only [h] using hq
  have hprime_mem (s : ℕ) (hs : s.Prime) (hsN : s ∣ N) :
      s = Nat.gcd a N ∨ s = Nat.gcd b N := by
    rcases hs.dvd_mul.mp (dvd_trans hsN hab) with hsa | hsb
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hga_prime).mp (Nat.dvd_gcd hsa hsN))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hgb_prime).mp (Nat.dvd_gcd hsb hsN))
  apply Finset.Subset.antisymm
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · exact hga_mem
    · exact hgb_mem
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with hs | hs
    · rw [hs]
      exact hprime_mem p hp (by simpa only [hN] using Nat.dvd_mul_right p q)
    · rw [hs]
      exact hprime_mem q hq (by simpa only [hN] using Nat.dvd_mul_left q p)

theorem solution (N₁ N₂ N m : ℕ) (hN₁ : N₁.Prime) (hN₂ : N₂.Prime)
    (hN : N = N₁ * N₂) (hm1 : 1 < m) (hmN : m < N) (hcop : Nat.Coprime m N)
    (heven : Even (period N m)) (hne : m ^ (period N m / 2) % N ≠ N - 1) :
    ({Nat.gcd (m ^ (period N m / 2) % N + 1) N,
      Nat.gcd (m ^ (period N m / 2) % N - 1) N} : Finset ℕ) = {N₁, N₂} := by
  have hNgt : 1 < N := lt_trans hm1 hmN
  have hNpos : 0 < N := lt_trans Nat.zero_lt_one hNgt
  haveI : NeZero N := ⟨ne_of_gt hNpos⟩
  haveI : Fact (1 < N) := ⟨hNgt⟩
  let r : ℕ := period N m
  let x : ℕ := m ^ (r / 2) % N
  have hrpos : 0 < r :=
    ((ZMod.isUnit_iff_coprime m N).mpr hcop).isOfFinOrder.orderOf_pos
  have hrdvd : 2 ∣ r := even_iff_two_dvd.mp heven
  have hr2 : 2 ≤ r := Nat.le_of_dvd hrpos hrdvd
  have hhalfpos : 0 < r / 2 := Nat.div_pos hr2 (by decide)
  have hhalflt : r / 2 < r := Nat.div_lt_self hrpos (by decide)
  have hxcast : (x : ZMod N) = (m : ZMod N) ^ (r / 2) := by
    simp only [x, ZMod.natCast_mod, Nat.cast_pow]
  have hxsq : (x : ZMod N) ^ 2 = 1 := by
    rw [hxcast, ← pow_mul, Nat.div_mul_cancel hrdvd]
    exact pow_orderOf_eq_one (m : ZMod N)
  have hxne0 : x ≠ 0 := by
    intro hx
    have hzero : (0 : ZMod N) = 1 := by simpa only [hx, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)] using hxsq
    exact zero_ne_one hzero
  have hxne1 : x ≠ 1 := by
    intro hx
    have hp : (m : ZMod N) ^ (r / 2) = 1 := by rw [← hxcast, hx, Nat.cast_one]
    exact pow_ne_one_of_lt_orderOf (ne_of_gt hhalfpos) hhalflt hp
  have hxgt : 1 < x := by omega
  have hxlt : x < N := Nat.mod_lt _ hNpos
  have hxplus : x + 1 < N := by
    change x ≠ N - 1 at hne
    omega
  have hxminus : 0 < x - 1 := by omega
  have hxminus_lt : x - 1 < N := by omega
  have hprod : N ∣ (x + 1) * (x - 1) := by
    apply (ZMod.natCast_eq_zero_iff ((x + 1) * (x - 1)) N).mp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    calc
      ((x : ZMod N) + 1) * ((x : ZMod N) - 1) = (x : ZMod N) ^ 2 - 1 := by ring
      _ = 0 := by rw [hxsq, sub_self]
  exact gcd_pair_semiprime_p2m N₁ N₂ N (x + 1) (x - 1) hN₁ hN₂ hN
    (by omega) hxminus hxplus hxminus_lt hprod
