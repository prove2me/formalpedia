-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a213892
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:53.374487+00:00
-- url     : https://prove2.me/submissions/e7cc38b2-e0b8-4674-b361-14634fca0a43

import Mathlib
import Definitions.hex_cd.hex_d4.Def_Sublemma_Rem_oeis_A213892

set_option autoImplicit false

open Problem

namespace OMAH

open Problem

theorem F_ss (a b n : ℕ) : F a b (n + 2) = 3 * F a b (n + 1) + F a b n := by
  rw [F]

theorem F_lin (a b : ℕ) (n : ℕ) :
    F a b n = a * F 1 0 n + b * F 0 1 n ∧
      F a b (n + 1) = a * F 1 0 (n + 1) + b * F 0 1 (n + 1) := by
  induction n with
  | zero => simp [F]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show F a b (k + 2) = a * F 1 0 (k + 2) + b * F 0 1 (k + 2)
    rw [F_ss a b k, F_ss 1 0 k, F_ss 0 1 k, ih.1, ih.2]
    ring

theorem C_shift (n : ℕ) : F 1 0 (n + 1) = F 0 1 n ∧ F 1 0 (n + 2) = F 0 1 (n + 1) := by
  induction n with
  | zero => simp [F]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show F 1 0 (k + 3) = F 0 1 (k + 2)
    rw [F_ss 1 0 (k + 1), F_ss 0 1 k, ih.2, ih.1]

theorem BC (n : ℕ) : F 0 1 (n + 1) = 3 * F 0 1 n + F 1 0 n := by
  rcases n with _ | k
  · simp [F]
  · show F 0 1 (k + 2) = 3 * F 0 1 (k + 1) + F 1 0 (k + 1)
    rw [F_ss, (C_shift k).1]

theorem Bpos (j : ℕ) : 1 ≤ F 0 1 (j + 1) := by
  induction j with
  | zero => simp [F]
  | succ k ih =>
    show 1 ≤ F 0 1 (k + 2)
    rw [F_ss]
    omega

theorem cassini (k : ℕ) :
    ((F 0 1 (k + 2) : ℤ) * (F 0 1 k : ℤ) - (F 0 1 (k + 1) : ℤ) ^ 2 = 1) ∨
      ((F 0 1 (k + 2) : ℤ) * (F 0 1 k : ℤ) - (F 0 1 (k + 1) : ℤ) ^ 2 = -1) := by
  induction k with
  | zero => right; simp [F]
  | succ k ih =>
    have e : (F 0 1 (k + 3) : ℤ) = 3 * (F 0 1 (k + 2) : ℤ) + (F 0 1 (k + 1) : ℤ) := by
      rw [F_ss 0 1 (k + 1)]; push_cast; ring
    have e2 : (F 0 1 (k + 2) : ℤ) = 3 * (F 0 1 (k + 1) : ℤ) + (F 0 1 k : ℤ) := by
      rw [F_ss 0 1 k]; push_cast; ring
    show ((F 0 1 (k + 3) : ℤ) * (F 0 1 (k + 1) : ℤ) - (F 0 1 (k + 2) : ℤ) ^ 2 = 1) ∨
      ((F 0 1 (k + 3) : ℤ) * (F 0 1 (k + 1) : ℤ) - (F 0 1 (k + 2) : ℤ) ^ 2 = -1)
    rcases ih with h1 | h1
    · right
      linear_combination (F 0 1 (k + 1) : ℤ) * e - (F 0 1 (k + 2) : ℤ) * e2 - h1
    · left
      linear_combination (F 0 1 (k + 1) : ℤ) * e - (F 0 1 (k + 2) : ℤ) * e2 - h1

section zm

variable (p : ℕ) [Fact p.Prime]

def bz (n : ℕ) : ZMod p := (F 0 1 n : ZMod p)

def cz (n : ℕ) : ZMod p := (F 1 0 n : ZMod p)

theorem bz_ss (n : ℕ) : bz p (n + 2) = 3 * bz p (n + 1) + bz p n := by
  unfold bz; rw [F_ss]; push_cast; ring

theorem bz_zero : bz p 0 = 0 := by simp [bz, F]

theorem bz_one : bz p 1 = 1 := by simp [bz, F]

theorem cz_eq (n : ℕ) : cz p n = bz p (n + 1) - 3 * bz p n := by
  unfold cz bz; rw [BC n]; push_cast; ring

theorem cz_succ (n : ℕ) : cz p (n + 1) = bz p n := by
  unfold cz bz; rw [(C_shift n).1]

theorem F_cast (a b n : ℕ) : (F a b n : ZMod p) = a * cz p n + b * bz p n := by
  unfold cz bz
  calc (F a b n : ZMod p) = ((a * F 1 0 n + b * F 0 1 n : ℕ) : ZMod p) := by
        rw [← (F_lin a b n).1]
    _ = _ := by push_cast; ring

theorem back0 : ∀ k, bz p k = 0 → bz p (k + 1) = 0 → False := by
  intro k
  induction k with
  | zero =>
    intro _ h1
    rw [bz_one] at h1
    exact one_ne_zero h1
  | succ k ih =>
    intro h1 h2
    have h2' : bz p (k + 2) = 0 := h2
    have r := bz_ss p k
    apply ih _ h1
    linear_combination h2' - r - 3 * h1

theorem backP (t : ℕ) (μ : ZMod p) :
    ∀ k, bz p (k + t) = μ * bz p k → bz p (k + t + 1) = μ * bz p (k + 1) → bz p t = 0 := by
  intro k
  induction k with
  | zero =>
    intro h1 _
    rw [Nat.zero_add] at h1
    rw [h1, bz_zero, mul_zero]
  | succ k ih =>
    intro h1 h2
    have e1 : k + 1 + t = k + t + 1 := by omega
    have e2 : k + 1 + t + 1 = k + t + 2 := by omega
    rw [e1] at h1
    rw [e2] at h2
    have h2' : bz p (k + t + 2) = μ * bz p (k + 2) := h2
    have r1 := bz_ss p (k + t)
    have r2 := bz_ss p k
    refine ih ?_ h1
    linear_combination h2' - r1 + μ * r2 - 3 * h1

theorem per (π : ℕ) (hπ : bz p π = 0) :
    ∀ n, bz p (n + π) = bz p (π + 1) * bz p n ∧
      bz p (n + π + 1) = bz p (π + 1) * bz p (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_add, hπ, bz_zero, mul_zero]
    · rw [Nat.zero_add, Nat.zero_add, bz_one, mul_one]
  | succ n ih =>
    have e1 : n + 1 + π = n + π + 1 := by omega
    rw [e1]
    refine ⟨ih.2, ?_⟩
    have r1 := bz_ss p (n + π)
    have r2 := bz_ss p n
    show bz p (n + π + 2) = bz p (π + 1) * bz p (n + 2)
    linear_combination r1 + 3 * ih.2 + ih.1 - bz p (π + 1) * r2

theorem perq (π : ℕ) (hπ : bz p π = 0) :
    ∀ q n, bz p (n + q * π) = bz p (π + 1) ^ q * bz p n := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
    intro n
    have e : n + (q + 1) * π = (n + q * π) + π := by ring
    rw [e, (per p π hπ _).1, ih, pow_succ]
    ring

noncomputable def psi (n : ℕ) : Option (ZMod p) :=
  if bz p n = 0 then none else some (-(cz p n) / bz p n)

theorem psi_inj (π : ℕ) (hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0) :
    ∀ k l, k < l → l < π → psi p k = psi p l → False := by
  intro k l hkl hl he
  have hbl : bz p l ≠ 0 := hmin l (by omega) hl
  rcases k with _ | k
  · unfold psi at he
    rw [if_pos (bz_zero p), if_neg hbl] at he
    cases he
  · have hbk : bz p (k + 1) ≠ 0 := hmin (k + 1) (by omega) (by omega)
    unfold psi at he
    rw [if_neg hbk, if_neg hbl] at he
    have he' := Option.some.inj he
    obtain ⟨t, rfl⟩ : ∃ t, l = k + t + 1 := ⟨l - k - 1, by omega⟩
    have ht : 1 ≤ t := by omega
    rw [div_eq_div_iff hbk hbl, cz_succ, cz_succ] at he'
    apply hmin t ht (by omega)
    apply backP p t (bz p (k + t + 1) / bz p (k + 1)) k
    · rw [div_mul_eq_mul_div, eq_div_iff hbk]
      linear_combination he'
    · rw [div_mul_cancel₀ _ hbk]

theorem psi_inj' (π : ℕ) (hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0) :
    Function.Injective (fun r : Fin π => psi p r.val) := by
  intro r1 r2 he
  by_contra hne
  have hne' : r1.val ≠ r2.val := fun h0 => hne (Fin.ext h0)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact psi_inj p π hmin _ _ hlt r2.isLt he
  · exact psi_inj p π hmin _ _ hlt r1.isLt he.symm

theorem psi_surj (π : ℕ) (hπ1 : 1 ≤ π) (hπ : bz p π = 0)
    (H : ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) :
    ∀ x : Option (ZMod p), ∃ r, r < π ∧ psi p r = x := by
  intro x
  rcases x with _ | ρ
  · exact ⟨0, by omega, by unfold psi; rw [if_pos (bz_zero p)]⟩
  · have hpp := (Fact.out : p.Prime).pos
    obtain ⟨n, hn⟩ := H 1 (ρ.val + p) le_rfl (by omega)
    have h0 : ((F 1 (ρ.val + p) n : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).2 hn
    rw [F_cast] at h0
    have hρ : ((ρ.val + p : ℕ) : ZMod p) = ρ := by
      push_cast
      rw [ZMod.natCast_zmod_val, CharP.cast_eq_zero, add_zero]
    rw [hρ, Nat.cast_one, one_mul] at h0
    have hμ0 : bz p (π + 1) ≠ 0 := fun h1 => back0 p π hπ h1
    have hn' : n % π + n / π * π = n := by
      have := Nat.mod_add_div n π
      linarith [mul_comm π (n / π)]
    have hn'' : n % π + 1 + n / π * π = n + 1 := by linarith
    have b1 : bz p n = bz p (π + 1) ^ (n / π) * bz p (n % π) := by
      have := perq p π hπ (n / π) (n % π)
      rwa [hn'] at this
    have b2 : bz p (n + 1) = bz p (π + 1) ^ (n / π) * bz p (n % π + 1) := by
      have := perq p π hπ (n / π) (n % π + 1)
      rwa [hn''] at this
    have c0 : cz p n = bz p (π + 1) ^ (n / π) * cz p (n % π) := by
      rw [cz_eq, cz_eq, b1, b2]; ring
    have hr : n % π < π := Nat.mod_lt _ (by omega)
    have hpow : bz p (π + 1) ^ (n / π) ≠ 0 := pow_ne_zero _ hμ0
    have h1 : cz p (n % π) + ρ * bz p (n % π) = 0 := by
      have h2 : bz p (π + 1) ^ (n / π) * (cz p (n % π) + ρ * bz p (n % π)) = 0 := by
        rw [c0, b1] at h0
        linear_combination h0
      exact (mul_eq_zero.1 h2).resolve_left hpow
    have hbr : bz p (n % π) ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero, cz_eq, hb] at h1
      apply back0 p (n % π) hb
      linear_combination h1
    refine ⟨n % π, hr, ?_⟩
    unfold psi
    rw [if_neg hbr]
    congr 1
    rw [div_eq_iff hbr]
    linear_combination (-1 : ZMod p) * h1

theorem dyn :
    (∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) ↔
      ((∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ F 0 1 j) ∧ p ∣ F 0 1 (p + 1)) := by
  constructor
  · intro H
    have hex : ∃ j, 1 ≤ j ∧ bz p j = 0 := by
      obtain ⟨n, hn⟩ := H 1 3 le_rfl (by norm_num)
      refine ⟨n + 1, by omega, ?_⟩
      have h0 : ((F 1 3 n : ℕ) : ZMod p) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod p) p _).2 hn
      rw [F_cast, cz_eq] at h0
      push_cast at h0
      linear_combination h0
    classical
    obtain ⟨π, hπe⟩ : ∃ π, π = Nat.find hex := ⟨_, rfl⟩
    have hsp := Nat.find_spec hex
    rw [← hπe] at hsp
    obtain ⟨hπ1, hπ⟩ := hsp
    have hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0 := by
      intro t ht1 ht hb
      rw [hπe] at ht
      exact Nat.find_min hex ht ⟨ht1, hb⟩
    have hinj := psi_inj' p π hmin
    have hsurj : Function.Surjective (fun r : Fin π => psi p r.val) := by
      intro x
      obtain ⟨r, hr, hx⟩ := psi_surj p π hπ1 hπ H x
      exact ⟨⟨r, hr⟩, hx⟩
    have c1 := Fintype.card_le_of_injective _ hinj
    have c2 := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_option, ZMod.card, Fintype.card_fin] at c1 c2
    have hπp : π = p + 1 := by omega
    rw [hπp] at hmin hπ
    refine ⟨fun j hj1 hjp hd => hmin j hj1 (by omega)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).2 hd), ?_⟩
    exact (CharP.cast_eq_zero_iff (ZMod p) p _).1 hπ
  · rintro ⟨hR1, hR2⟩ f1 f2 _ _
    have hmin : ∀ t, 1 ≤ t → t < p + 1 → bz p t ≠ 0 := fun t h1 h2 hb =>
      hR1 t h1 (by omega) ((CharP.cast_eq_zero_iff (ZMod p) p _).1 hb)
    have hinj := psi_inj' p (p + 1) hmin
    have hbij := (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Fintype.card_option, ZMod.card, Fintype.card_fin]⟩
    by_cases hf1 : (f1 : ZMod p) = 0
    · refine ⟨0, ?_⟩
      have h3 := (CharP.cast_eq_zero_iff (ZMod p) p _).1 hf1
      simpa [F] using h3
    · obtain ⟨r, hr⟩ := hbij.2 (some ((f2 : ZMod p) / f1))
      have hr' : psi p r.val = some ((f2 : ZMod p) / f1) := hr
      have hbr : bz p r.val ≠ 0 := by
        intro hb
        unfold psi at hr'
        rw [if_pos hb] at hr'
        cases hr'
      unfold psi at hr'
      rw [if_neg hbr] at hr'
      have e := Option.some.inj hr'
      rw [div_eq_div_iff hbr hf1] at e
      refine ⟨r.val, (CharP.cast_eq_zero_iff (ZMod p) p _).1 ?_⟩
      rw [F_cast]
      linear_combination (-1 : ZMod p) * e

end zm

theorem cfList_succ (f : ℕ) (q : ℚ) :
    cfList (f + 1) q =
      if q = ((⌊q⌋ : ℤ) : ℚ) then [⌊q⌋] else ⌊q⌋ :: cfList f (1 / (q - ⌊q⌋)) := by
  rw [cfList]

theorem floor_div (a b : ℤ) (hb : 0 < b) : ⌊(a : ℚ) / (b : ℚ)⌋ = a / b := by
  rw [Int.floor_eq_iff]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [div_lt_iff₀ hb']
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem ediv_eq_of (x c e : ℤ) (hc : 0 < c) (h1 : e * c ≤ x) (h2 : x < (e + 1) * c) :
    x / c = e := by
  apply le_antisymm
  · have h3 := Int.ediv_lt_of_lt_mul hc h2
    omega
  · exact (Int.le_ediv_iff_mul_le hc).2 h1

theorem head_cf (f : ℕ) (a b : ℤ) (hb : 0 < b) :
    (cfList (f + 1) ((a : ℚ) / (b : ℚ))).headD 0 = a / b := by
  rw [cfList_succ]
  split_ifs <;> simp [floor_div a b hb]

theorem L : ∀ (f : ℕ) (a b c d dflt : ℤ), 2 ≤ b → b ≤ a → b ≤ (f : ℤ) → 0 < c → 2 * c ≤ a →
    0 ≤ d → (a * d - b * c = 1 ∨ a * d - b * c = -1) →
    (cfList f ((a : ℚ) / (b : ℚ))).getLastD dflt = (a - 1) / c := by
  intro f
  induction f with
  | zero =>
    intro a b c d dflt hb _ hf
    have hf0 : b ≤ 0 := by simpa using hf
    omega
  | succ f ih =>
    intro a b c d dflt hb hba hf hc hca hd hdet
    have hf' : b ≤ (f : ℤ) + 1 := by push_cast at hf; exact hf
    have hb0 : 0 < b := by omega
    obtain ⟨k, hk⟩ : ∃ k, k = a / b := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = a % b := ⟨_, rfl⟩
    have hak : a = b * k + r := by
      rw [hk, hr]
      have h1 := Int.mul_ediv_add_emod a b
      linarith
    have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg a (by omega)
    have hrb : r < b := by rw [hr]; exact Int.emod_lt_of_pos a hb0
    have hk1 : 1 ≤ k := by rw [hk]; exact (Int.le_ediv_iff_mul_le hb0).2 (by omega)
    have hrne : r ≠ 0 := by
      intro h0
      have h1 : b ∣ a * d - b * c := by
        rw [hak, h0]; exact ⟨k * d - c, by ring⟩
      rcases hdet with h2 | h2 <;> rw [h2] at h1
      · have h3 := Int.le_of_dvd one_pos h1; omega
      · have h3 := Int.le_of_dvd one_pos ((dvd_neg).1 h1); omega
    have hr1 : 1 ≤ r := by omega
    have hd1 : 1 ≤ d := by
      by_contra hcon
      have hd0 : d = 0 := by omega
      have h1 : b * 1 ≤ b * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [hd0] at hdet
      rcases hdet with h2 | h2 <;> nlinarith
    have h2d : 2 * d ≤ b := by
      by_contra hcon
      have h1 : b + 1 ≤ 2 * d := by omega
      have h2 : a * (b + 1) ≤ a * (2 * d) := mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : b * (2 * c) ≤ b * a := mul_le_mul_of_nonneg_left hca (by omega)
      have ha2 : a ≤ 2 := by rcases hdet with h4 | h4 <;> nlinarith
      have ha : a = 2 := by omega
      have hb2 : b = 2 := by omega
      rw [ha, hb2] at hdet
      omega
    have hkd : k * d ≤ c := by
      by_contra hcon
      have h1 : c + 1 ≤ k * d := by omega
      have h2 : b * (c + 1) ≤ b * (k * d) := mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : 1 * 1 ≤ r * d := mul_le_mul hr1 hd1 (by omega) (by omega)
      rw [hak] at hdet
      rcases hdet with h4 | h4 <;> nlinarith
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
    have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hrne
    have haq : (a : ℚ) = b * k + r := by exact_mod_cast hak
    have hq : (a : ℚ) / (b : ℚ) ≠ ((⌊(a : ℚ) / (b : ℚ)⌋ : ℤ) : ℚ) := by
      rw [floor_div a b hb0, ← hk]
      intro h0
      rw [div_eq_iff hbq] at h0
      have h0' : a = k * b := by exact_mod_cast h0
      have : r = 0 := by linarith [mul_comm k b]
      exact hrne this
    have e0 : (1 : ℚ) / ((a : ℚ) / (b : ℚ) - ((k : ℤ) : ℚ)) = (b : ℚ) / (r : ℚ) := by
      have e1 : (a : ℚ) / (b : ℚ) - ((k : ℤ) : ℚ) = (r : ℚ) / (b : ℚ) := by
        rw [eq_div_iff hbq, sub_mul, div_mul_cancel₀ _ hbq, haq]; ring
      rw [e1, one_div_div]
    have hstep : cfList (f + 1) ((a : ℚ) / (b : ℚ)) = k :: cfList f ((b : ℚ) / (r : ℚ)) := by
      rw [cfList_succ, if_neg hq, floor_div a b hb0, ← hk, e0]
    rw [hstep]
    by_cases hr1' : r = 1
    · rcases f with _ | f'
      · simp at hf'; omega
      · have hlast : cfList (f' + 1) ((b : ℚ) / (r : ℚ)) = [b] := by
          rw [hr1', cfList_succ]; simp
        rw [hlast]
        have hll : List.getLastD [k, b] dflt = b := rfl
        rw [hll]
        have hg : b * (c - k * d) = d - 1 ∨ b * (c - k * d) = d + 1 := by
          rw [hak, hr1'] at hdet
          rcases hdet with h2 | h2
          · left; linarith
          · right; linarith
        have hg0 : 0 ≤ c - k * d := by omega
        have hdc : d = 1 ∧ c = k := by
          by_cases hz : c - k * d = 0
          · rw [hz, mul_zero] at hg
            have hd' : d = 1 := by omega
            refine ⟨hd', ?_⟩
            rw [hd', mul_one] at hz
            omega
          · exfalso
            have hz1 : 1 ≤ c - k * d := by omega
            have h3 : b * 1 ≤ b * (c - k * d) := mul_le_mul_of_nonneg_left hz1 (by omega)
            have hd' : d = 1 := by rcases hg with h2 | h2 <;> omega
            have hb2 : b = 2 := by rcases hg with h2 | h2 <;> omega
            have hz2 : 1 ≤ c - k := by rw [hd', mul_one] at hz1; exact hz1
            have ha' : a = 2 * k + 1 := by rw [hak, hb2, hr1']
            rw [ha', hd', hb2] at hdet
            omega
        obtain ⟨hd', hc'⟩ := hdc
        symm
        apply ediv_eq_of _ _ _ hc
        · rw [hak, hr1', hc']; linarith
        · rw [hak, hr1', hc']; nlinarith
    · have hr2 : 2 ≤ r := by omega
      have hih := ih b r d (c - k * d) k hr2 hrb.le (by omega) (by omega) h2d (by omega)
        (by
          rw [hak] at hdet
          rcases hdet with h2 | h2
          · right; linarith
          · left; linarith)
      rw [List.getLastD_cons, hih]
      symm
      apply ediv_eq_of _ _ _ hc
      · have he1 : (b - 1) / d * d ≤ b - 1 := Int.ediv_mul_le _ (by omega)
        have h1 : (b - 1) / d * d * c ≤ (b - 1) * c := mul_le_mul_of_nonneg_right he1 hc.le
        have hdc : d ≤ c := by
          have h2 : 1 * d ≤ k * d := mul_le_mul_of_nonneg_right hk1 hd
          omega
        have h5 : (b - 1) / d * c * d ≤ (a - 1) * d := by
          rcases hdet with h2 | h2
          · nlinarith
          · have hne : c ≠ d := by
              intro hcd
              rw [hcd] at h2
              have h6 : 0 ≤ (a - b) * d := mul_nonneg (by omega) hd
              nlinarith
            have h7 : d + 1 ≤ c := by omega
            nlinarith
        exact le_of_mul_le_mul_right h5 (by omega)
      · have he2 : b - 1 < ((b - 1) / d + 1) * d := Int.lt_ediv_add_one_mul_self _ (by omega)
        have h8 : a * d ≤ ((b - 1) / d + 1) * c * d := by
          by_cases hlt : b < ((b - 1) / d + 1) * d
          · have h9 : (b + 1) * c ≤ ((b - 1) / d + 1) * d * c :=
              mul_le_mul_of_nonneg_right (by omega) hc.le
            rcases hdet with h2 | h2 <;> nlinarith
          · have heq : b = ((b - 1) / d + 1) * d := by omega
            rcases hdet with h2 | h2
            · exfalso
              have h10 : d * (a - ((b - 1) / d + 1) * c) = 1 := by
                have h11 : b * c = ((b - 1) / d + 1) * d * c := by rw [← heq]
                linarith
              have hd' : d = 1 := Int.eq_one_of_mul_eq_one_right hd h10
              rw [hd', mul_one] at h2
              rw [hak] at h2
              by_cases hck : c ≤ k
              · have h12 : b * c ≤ b * k := mul_le_mul_of_nonneg_left hck (by omega)
                omega
              · have h12 : b * (k + 1) ≤ b * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
                have h13 : b * (k + 1) = b * k + b := by ring
                omega
            · have h11 : b * c = ((b - 1) / d + 1) * d * c := by rw [← heq]
              nlinarith
        have h14 : a ≤ ((b - 1) / d + 1) * c := le_of_mul_le_mul_right h8 (by omega)
        omega

theorem L' (a b c d dflt : ℤ) (hb : 2 ≤ b) (hba : b ≤ a) (hc : 0 < c) (hca : 2 * c ≤ a)
    (hd : 0 ≤ d) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (cfList (((a : ℚ) / (b : ℚ)).den + 1) ((a : ℚ) / (b : ℚ))).getLastD dflt = (a - 1) / c := by
  have hden : ((((a : ℚ) / (b : ℚ)).den : ℕ) : ℤ) = b := by
    have hco : IsCoprime a b := by
      rcases hdet with h1 | h1
      · exact ⟨d, -c, by linear_combination h1⟩
      · exact ⟨-d, c, by linear_combination (-1 : ℤ) * h1⟩
    exact Rat.den_div_eq_of_coprime (by omega) (Int.isCoprime_iff_gcd_eq_one.1 hco)
  exact L _ a b c d dflt hb hba (by push_cast; omega) hc hca hd hdet

theorem cfVal_cons_ne (x : ℕ) (l : List ℕ) (hl : l ≠ []) :
    cfVal (x :: l) = (x : ℚ) + 1 / cfVal l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y t => rw [cfVal]

theorem cfVal_rep (n : ℕ) (hn : 1 ≤ n) : ∀ j, cfVal (List.replicate j 3 ++ [n]) =
    ((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ)) /
      ((n : ℚ) * (F 0 1 j : ℚ) + (F 1 0 j : ℚ)) := by
  intro j
  induction j with
  | zero => simp [cfVal, F]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, cfVal_cons_ne _ _ (by simp), ih]
    have hD : (n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ) ≠ 0 := by
      have h1 : (1 : ℚ) ≤ (F 0 1 (j + 1) : ℚ) := by exact_mod_cast Bpos j
      have h2 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have h3 : (0 : ℚ) ≤ (F 0 1 j : ℚ) := by positivity
      nlinarith
    have eC : (F 1 0 (j + 1) : ℚ) = (F 0 1 j : ℚ) := by rw [(C_shift j).1]
    have e2 : (F 0 1 (j + 2) : ℚ) = 3 * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ) := by
      rw [F_ss]; push_cast; ring
    have e3 : (F 0 1 (j + 1) : ℚ) = 3 * (F 0 1 j : ℚ) + (F 1 0 j : ℚ) := by
      rw [BC j]; push_cast; ring
    show ((3 : ℕ) : ℚ) + 1 / (((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ)) /
        ((n : ℚ) * (F 0 1 j : ℚ) + (F 1 0 j : ℚ))) =
      ((n : ℚ) * (F 0 1 (j + 2) : ℚ) + (F 0 1 (j + 1) : ℚ)) /
        ((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 1 0 (j + 1) : ℚ))
    rw [eC, e2, one_div_div, eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    push_cast
    rw [e3]
    ring

theorem cfVal_full (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * cfVal (n :: List.replicate (k + 1) 3 ++ [n]) =
      ((((n : ℤ) * ((n : ℤ) ^ 2 * (F 0 1 (k + 2) : ℤ) + 2 * (n : ℤ) * (F 0 1 (k + 1) : ℤ)
        + (F 0 1 k : ℤ)) : ℤ)) : ℚ) /
      ((((n : ℤ) * (F 0 1 (k + 2) : ℤ) + (F 0 1 (k + 1) : ℤ) : ℤ)) : ℚ) := by
  rw [List.cons_append, cfVal_cons_ne _ _ (by simp), cfVal_rep n hn (k + 1), (C_shift k).1]
  have hD : (n : ℚ) * (F 0 1 (k + 2) : ℚ) + (F 0 1 (k + 1) : ℚ) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (F 0 1 (k + 2) : ℚ) := by exact_mod_cast Bpos (k + 1)
    have h2 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h3 : (0 : ℚ) ≤ (F 0 1 (k + 1) : ℚ) := by positivity
    nlinarith
  show (n : ℚ) * ((n : ℚ) + 1 / (((n : ℚ) * (F 0 1 (k + 2) : ℚ) + (F 0 1 (k + 1) : ℚ)) /
      ((n : ℚ) * (F 0 1 (k + 1) : ℚ) + (F 0 1 k : ℚ)))) = _
  push_cast
  rw [one_div_div, eq_div_iff hD, mul_assoc, add_mul, div_mul_cancel₀ _ hD]
  ring

theorem K (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hv : ¬ p ∣ F 0 1 m) :
    ((prodCF p m).headD 0 = (prodCF p m).getLastD 0) ↔ p ∣ F 0 1 (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (p : ℤ) := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by rw [hn]; exact_mod_cast hp.two_le
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (F 0 1 k : ℤ) := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v : ℤ, v = (F 0 1 (k + 1) : ℤ) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : ℤ, w = (F 0 1 (k + 2) : ℤ) := ⟨_, rfl⟩
  have hw : w = 3 * v + u := by rw [hw', hv', hu, F_ss]; push_cast; ring
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv1 : 1 ≤ v := by rw [hv']; exact_mod_cast Bpos k
  have hcas : w * u - v ^ 2 = 1 ∨ w * u - v ^ 2 = -1 := by
    rw [hw', hv', hu]; exact cassini k
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = n ^ 2 * w + 2 * n * v + u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = n * w + v := ⟨_, rfl⟩
  have hq : (p : ℚ) * cfVal (p :: List.replicate (k + 1) 3 ++ [p]) =
      ((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ) := by
    rw [cfVal_full p k hp.one_le, hP, hQ, hn, hu, hv', hw']
  have hprod : prodCF p (k + 1) =
      cfList ((((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ)).den + 1) (((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ)) := by
    simp only [prodCF, hq]
  have hw3 : 3 ≤ w := by omega
  have hnw : 2 * 3 ≤ n * w := mul_le_mul hn2 hw3 (by omega) (by omega)
  have hQ2 : 2 ≤ Q := by omega
  have hQ0 : 0 < Q := by omega
  have hnv : 2 * 1 ≤ n * v := mul_le_mul hn2 hv1 (by omega) (by omega)
  have hPQ : P = n * Q + (n * v + u) := by rw [hP, hQ]; ring
  have haQ : n * Q + 2 ≤ P := by omega
  have hnQ : 2 * Q ≤ n * Q := mul_le_mul_of_nonneg_right hn2 hQ0.le
  have hP0 : 0 ≤ P := by omega
  have hnP : 2 * P ≤ n * P := mul_le_mul_of_nonneg_right hn2 hP0
  have hnnQ : n * (n * Q) ≤ n * P := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdetP : P * w - Q * Q = w * u - v ^ 2 := by rw [hP, hQ]; ring
  have hba : Q ≤ n * P := by omega
  rw [hprod, head_cf _ _ _ hQ0]
  constructor
  · intro hE
    by_contra hnd
    have : Fact p.Prime := ⟨hp⟩
    have hvz : (F 0 1 (k + 1) : ZMod p) ≠ 0 := fun h0 =>
      hv ((CharP.cast_eq_zero_iff (ZMod p) p _).1 h0)
    obtain ⟨x, hxe⟩ : ∃ x : ZMod p,
        x = -(F 0 1 (k + 2) : ZMod p) * ((F 0 1 (k + 1) : ZMod p))⁻¹ := ⟨_, rfl⟩
    have hx : ((x.val * F 0 1 (k + 1) + F 0 1 (k + 2) : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hxe, mul_assoc, inv_mul_cancel₀ hvz]
      ring
    obtain ⟨t0, ht0⟩ := (CharP.cast_eq_zero_iff (ZMod p) p _).1 hx
    have hsl : x.val < p := ZMod.val_lt x
    have hs0 : x.val ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at ht0
      exact hnd ⟨t0, ht0⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = (x.val : ℤ) := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by
      rw [hs]
      have : 1 ≤ x.val := by omega
      exact_mod_cast this
    have hs2 : s ≤ n - 1 := by
      have : s < n := by rw [hs, hn]; exact_mod_cast hsl
      omega
    have hst0 : s * v + w = n * (t0 : ℤ) := by
      rw [hs, hv', hw', hn]; exact_mod_cast ht0
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = s * w + (t0 : ℤ) := ⟨_, rfl⟩
    have hst : s * Q + w = n * t := by rw [hQ, ht]; linear_combination hst0
    have htn : 0 ≤ t := by
      rw [ht]
      exact add_nonneg (mul_nonneg (by omega) (by omega)) (Int.natCast_nonneg _)
    have hdet1 : n * P * t - Q * (Q + s * P) = w * u - v ^ 2 := by
      have h1 : n * P * t - Q * (Q + s * P) = P * (n * t - s * Q) - Q * Q := by ring
      have h2 : n * t - s * Q = w := by linarith
      rw [h1, h2, hdetP]
    have hsP : 1 * P ≤ s * P := mul_le_mul_of_nonneg_right hs1 hP0
    by_cases hc1 : 2 * (Q + s * P) ≤ n * P
    · have hl := L' (n * P) Q (Q + s * P) t 0 hQ2 hba (by omega) hc1 htn
        (by rw [hdet1]; exact hcas)
      rw [hl] at hE
      have h3 : n * P ≤ n * (Q + s * P) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h1 : (n * P - 1) / (Q + s * P) < n :=
        Int.ediv_lt_of_lt_mul (by omega) (by omega)
      have h4 : n * Q ≤ n * P := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : n ≤ n * P / Q := (Int.le_ediv_iff_mul_le hQ0).2 h4
      omega
    · have hsQ : s * Q ≤ (n - 1) * Q := mul_le_mul_of_nonneg_right hs2 hQ0.le
      have hwQ : w ≤ Q := by
        have h1 : 2 * w ≤ n * w := mul_le_mul_of_nonneg_right hn2 (by omega)
        omega
      have htQ : t ≤ Q := by
        by_contra hcon
        have h3 : n * (Q + 1) ≤ n * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      have hnsP : 1 * P ≤ (n - s) * P := mul_le_mul_of_nonneg_right (by omega) hP0
      have hc2 : P - Q ≤ n * P - (Q + s * P) := by linarith
      have hc2pos : 0 < n * P - (Q + s * P) := by omega
      have hl := L' (n * P) Q (n * P - (Q + s * P)) (Q - t) 0 hQ2 hba hc2pos (by omega)
        (by omega)
        (by
          have h1 : n * P * (Q - t) - Q * (n * P - (Q + s * P)) =
              -(n * P * t - Q * (Q + s * P)) := by ring
          rw [h1, hdet1]
          rcases hcas with h2 | h2
          · right; omega
          · left; omega)
      rw [hl] at hE
      have hn1P : 1 * P ≤ (n - 1) * P := mul_le_mul_of_nonneg_right (by omega) hP0
      have hA : P ≤ n * (P - Q) := by linarith
      have hB : n * P ≤ n * (n * (P - Q)) := mul_le_mul_of_nonneg_left hA (by omega)
      have hC : n ^ 2 * (P - Q) ≤ n ^ 2 * (n * P - (Q + s * P)) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h1 : (n * P - 1) / (n * P - (Q + s * P)) < n ^ 2 :=
        Int.ediv_lt_of_lt_mul hc2pos (by linarith)
      have h2 : n ^ 2 ≤ n * P / Q := (Int.le_ediv_iff_mul_le hQ0).2 (by linarith)
      omega
  · intro hd
    obtain ⟨s0, hs0⟩ := hd
    have hws : w = n * (s0 : ℤ) := by rw [hw', hn]; exact_mod_cast hs0
    have hdet2 : n * P * (s0 : ℤ) - Q * Q = 1 ∨ n * P * (s0 : ℤ) - Q * Q = -1 := by
      have h1 : n * P * (s0 : ℤ) - Q * Q = P * w - Q * Q := by rw [hws]; ring
      rw [h1, hdetP]; exact hcas
    rw [L' (n * P) Q Q (s0 : ℤ) 0 hQ2 hba hQ0 (by omega) (Int.natCast_nonneg _) hdet2]
    symm
    apply ediv_eq_of _ _ _ hQ0
    · have h1 := Int.ediv_mul_le (n * P) hQ0.ne'
      have h2 : n * P / Q * Q ≠ n * P := by
        intro he
        obtain ⟨g, hg⟩ : ∃ g, n * P = g * Q := ⟨_, he.symm⟩
        have hdv : Q ∣ n * P * (s0 : ℤ) - Q * Q := ⟨g * (s0 : ℤ) - Q, by rw [hg]; ring⟩
        rcases hdet2 with h3 | h3 <;> rw [h3] at hdv
        · have h4 := Int.le_of_dvd one_pos hdv; omega
        · have h4 := Int.le_of_dvd one_pos ((dvd_neg).1 hdv); omega
      exact Int.le_sub_one_of_lt (lt_of_le_of_ne h1 h2)
    · have h1 := Int.lt_ediv_add_one_mul_self (n * P) hQ0
      omega

def SS (p : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ (prodCF p m).headD 0 = (prodCF p m).getLastD 0}

theorem isTerm_iff (p : ℕ) : IsTerm p ↔ (2 ≤ p ∧ sInf (SS p) = p) := Iff.rfl

end OMAH

open Problem OMAH in
theorem solution :
    ∀ p : ℕ, p.Prime →
      (IsTerm p ↔ ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine Iff.trans ?_ (dyn p).symm
  rw [isTerm_iff]
  constructor
  · rintro ⟨_, hh⟩
    have hne : (SS p).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, Nat.sInf_empty] at hh
      have := hp.pos
      omega
    have hmem : p ∈ SS p := by
      have h1 := Nat.sInf_mem hne
      rwa [hh] at h1
    have hmin : ∀ m, m ∈ SS p → p ≤ m := by
      intro m hm
      have h1 := Nat.sInf_le hm
      rwa [hh] at h1
    have claim : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ F 0 1 j := by
      intro j
      induction j with
      | zero => intro h1; omega
      | succ j ih =>
        intro _ hj
        rcases j with _ | k
        · intro hd
          have h1 : F 0 1 1 = 1 := by simp [F]
          have h2 : p ∣ 1 := by rw [← h1]; exact hd
          have h3 := Nat.le_of_dvd one_pos h2
          have h4 := hp.two_le
          omega
        · intro hd
          have h1 := (K p (k + 1) hp (by omega) (ih (by omega) (by omega))).2 hd
          have h2 := hmin (k + 1) ⟨by omega, h1⟩
          omega
    refine ⟨claim, ?_⟩
    exact (K p p hp hp.pos (claim p hp.pos le_rfl)).1 hmem.2
  · rintro ⟨hR1, hR2⟩
    refine ⟨hp.two_le, ?_⟩
    have hmem : p ∈ SS p := ⟨hp.pos, (K p p hp hp.pos (hR1 p hp.pos le_rfl)).2 hR2⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨p, hmem⟩
    intro m hm
    by_contra hlt
    have h1 := (K p m hp hm.1 (hR1 m hm.1 (by omega))).1 hm.2
    exact hR1 (m + 1) (by omega) (by omega) h1
