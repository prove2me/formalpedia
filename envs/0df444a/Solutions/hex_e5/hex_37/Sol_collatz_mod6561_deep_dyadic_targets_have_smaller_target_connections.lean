-- Prove2me | solution 1 for collatz_mod6561_deep_dyadic_targets_have_smaller_target_connections
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:11:12.897133+00:00
-- url     : https://prove2.me/submissions/8a91b86b-69e8-4b43-875a-f889443b00f2

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate

private def targets : List ℕ := [182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554]

private structure ClassShift where
  origin : ℕ
  evenTo : ℕ
  evenShift : ℕ
  oddTo : ℕ
  oddShift : ℕ

private def steps : List ClassShift := [
  ⟨182, 506, 54, 6095, 324⟩,
  ⟨263, 911, 108, 6500, 162⟩,
  ⟨506, 1154, 108, 182, 162⟩,
  ⟨668, 992, 54, 5609, 810⟩,
  ⟨911, 2855, 324, 263, 324⟩,
  ⟨992, 1640, 108, 668, 162⟩,
  ⟨1154, 2450, 216, 506, 324⟩,
  ⟨1640, 3584, 324, 992, 324⟩,
  ⟨2180, 668, 234, 1640, 270⟩,
  ⟨2369, 2693, 54, 6554, 1188⟩,
  ⟨2450, 3098, 108, 1154, 648⟩,
  ⟨2693, 4313, 270, 2369, 162⟩,
  ⟨2855, 3179, 54, 911, 972⟩,
  ⟨3098, 6554, 90, 2450, 324⟩,
  ⟨3179, 3827, 108, 2855, 162⟩,
  ⟨3584, 4556, 162, 2180, 702⟩,
  ⟨3827, 6095, 378, 3179, 324⟩,
  ⟨4070, 5042, 162, 3098, 486⟩,
  ⟨4313, 5285, 162, 2693, 810⟩,
  ⟨4556, 5528, 162, 3584, 486⟩,
  ⟨5042, 5366, 54, 4070, 486⟩,
  ⟨5285, 5609, 54, 4313, 486⟩,
  ⟨5366, 6014, 108, 5042, 162⟩,
  ⟨5528, 6500, 162, 4556, 486⟩,
  ⟨5609, 2180, 36, 5285, 162⟩,
  ⟨6014, 2369, 486, 5366, 324⟩,
  ⟨6095, 182, 108, 3827, 1134⟩,
  ⟨6500, 263, 54, 5528, 486⟩,
  ⟨6554, 4070, 72, 6014, 270⟩
]

private def smallPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | j+1, e =>
    let p := smallPower m j (e/2)
    (2^(e%2)*p*p)%m

private theorem smallPower_eq (m j e : ℕ) (he : e < 2^j) :
    smallPower m j e = 2^e % m := by
  induction j generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    simp [hz,smallPower]
  | succ j ih =>
    have hh : e/2 < 2^j := by rw [pow_succ] at he; omega
    have hsplit : e%2 + e/2 + e/2 = e := by omega
    have hbase : 2^(e%2)*2^(e/2)*2^(e/2)=2^e := by
      rw [← pow_add,← pow_add,hsplit]
    rw [smallPower, ih (e/2) hh, ←hbase]
    exact ((Nat.ModEq.refl (2^(e%2))).mul (Nat.mod_modEq _ _)).mul (Nat.mod_modEq _ _)

private def valid (s : ClassShift) : Prop :=
  s.evenTo ∈ targets ∧ s.evenTo < 6561 ∧ 0 < s.evenShift ∧ s.evenShift ≤ 486 ∧
    (smallPower 6561 11 s.evenShift * s.evenTo)%6561 = s.origin ∧
  s.oddTo ∈ targets ∧ s.oddTo < 6561 ∧ 0 < s.oddShift ∧ s.oddShift ≤ 1188 ∧
    (smallPower 19683 11 s.oddShift * (3*s.oddTo+1))%19683 = 3*s.origin+1

private instance validDecidable (s : ClassShift) : Decidable (valid s) := by
  unfold valid
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem allStepsValid : steps.all (fun s => decide (valid s)) = true := by decide +kernel

private theorem stepFor (r : ℕ) (hr : r ∈ targets) :
    ∃ s ∈ steps, s.origin = r ∧ valid s := by
  have hcover : steps.map ClassShift.origin = targets := rfl
  rw [← hcover] at hr
  obtain ⟨s, hs, hfrom⟩ := List.mem_map.mp hr
  exact ⟨s, hs, hfrom, of_decide_eq_true (List.all_eq_true.mp allStepsValid s hs)⟩

private theorem cEven (x : ℕ) (hx : x%2=0) : collatzStep x=x/2 := by
  rw [collatzStep,if_pos (Nat.even_iff.mpr hx)]

private theorem cOdd (x : ℕ) (hx : x%2=1) : collatzStep x=3*x+1 := by
  rw [collatzStep,if_neg (by rw [Nat.even_iff,hx]; decide)]

private theorem halves (q x : ℕ) : collatzStep^[q] (2^q*x) = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : 2^(q+1)*x = 2*(2^q*x) := by rw [pow_succ]; ac_rfl
    rw [Function.iterate_succ_apply, he, cEven _ (by omega)]
    convert ih using 2
    omega

private theorem matchEven (n : ℕ) (hn : 0 < n) (s : ClassShift)
    (hsource : n%6561=s.origin) (hcheck : valid s) (hdiv : (2:ℕ)^s.evenShift ∣ n) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ k%6561 ∈ targets ∧
      collatzStep^[a] n = collatzStep^[b] k := by
  obtain ⟨hmem,htbound,hpos,hbound,heq,_,_,_,_,_⟩ := hcheck
  have hsmallPower := smallPower_eq 6561 11 s.evenShift (by change s.evenShift < 2048; omega)
  rw [hsmallPower,Nat.mod_mul_mod] at heq
  let q := s.evenShift
  obtain ⟨k,hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hk
    omega
  have hpow : 1 < (2:ℕ)^q := Nat.pow_lt_pow_right (by decide : 1 < 2) hpos
  have hsmall : k < n := by
    rw [hk]
    simpa using Nat.mul_lt_mul_of_pos_right hpow hkpos
  have hcong : Nat.ModEq 6561 (2^q*k) (2^q*s.evenTo) := by
    change (2^q*k)%6561 = _
    rw [← hk, hsource, heq]
  have hbase : Nat.Coprime 6561 2 := by decide +kernel
  have hcop : Nat.Coprime 6561 (2^q) := hbase.pow_right q
  have hcancel : Nat.ModEq 6561 k s.evenTo :=
    Nat.ModEq.cancel_left_of_coprime (m := 6561) (c := 2^q) hcop hcong
  change k%6561 = s.evenTo%6561 at hcancel
  have hkmod : k%6561 = s.evenTo :=
    hcancel.trans (Nat.mod_eq_of_lt htbound)
  refine ⟨k, q, 0, hkpos, hsmall, by rwa [hkmod], ?_⟩
  rw [Function.iterate_zero_apply, hk, halves]

private theorem matchOdd (n : ℕ) (s : ClassShift)
    (hsource : n%6561=s.origin) (hcheck : valid s) (hdiv : (2:ℕ)^(s.oddShift+1) ∣ 3*n+1) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ k%6561 ∈ targets ∧
      collatzStep^[a] n = collatzStep^[b] k := by
  obtain ⟨_,_,_,_,_,hmem,htbound,hpos,hbound,heq⟩ := hcheck
  have hsmallPower := smallPower_eq 19683 11 s.oddShift (by change s.oddShift < 2048; omega)
  rw [hsmallPower,Nat.mod_mul_mod] at heq
  let q := s.oddShift
  obtain ⟨z,hz⟩ := hdiv
  let y := 2*z
  have hy : 3*n+1 = 2^q*y := by
    dsimp [y]
    rw [hz, pow_succ, Nat.mul_assoc]
  have hnOdd : n%2=1 := by
    have hd : 2 ∣ 3*n+1 := ⟨2^q*z, by rw [hy]; dsimp [y]; ac_rfl⟩
    exact by omega
  have hzpos : 0 < z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hz
    omega
  have hraw : (3*n+1)%19683 = 3*(n%6561)+1 := by omega
  have hcong : Nat.ModEq 19683 (2^q*y) (2^q*(3*s.oddTo+1)) := by
    change (2^q*y)%19683 = _
    rw [← hy, hraw,hsource,heq]
  have hbase : Nat.Coprime 19683 2 := by decide +kernel
  have hcop : Nat.Coprime 19683 (2^q) := hbase.pow_right q
  have hcancel : Nat.ModEq 19683 y (3*s.oddTo+1) :=
    Nat.ModEq.cancel_left_of_coprime (m := 19683) (c := 2^q) hcop hcong
  change y%19683 = (3*s.oddTo+1)%19683 at hcancel
  have hmod : y%19683 = 3*s.oddTo+1 :=
    hcancel.trans (Nat.mod_eq_of_lt (by omega))
  let k := (y-1)/3
  have heqk : 3*k+1=y := by dsimp [k]; omega
  have hmodk : k%6561 = s.oddTo := by omega
  have hkpos : 0 < k := by dsimp [y] at *; omega
  have hkodd : k%2=1 := by dsimp [y] at heqk; omega
  have hpow : 1 < (2:ℕ)^q := Nat.pow_lt_pow_right (by decide : 1 < 2) hpos
  have hsmall : k < n := by
    have hprod := Nat.mul_lt_mul_of_pos_right hpow (by omega : 0 < y)
    omega
  refine ⟨k, q+1, 1, hkpos, hsmall, by rwa [hmodk], ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_one, cOdd n hnOdd, cOdd k hkodd,
    hy, halves, heqk]

theorem solution (n : ℕ) (hn : 0 < n)
    (hclass : n%6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ))
    (hdiv : (2:ℕ)^486 ∣ n ∨ (2:ℕ)^1189 ∣ 3*n+1) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ k%6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ) ∧
      collatzStep^[a] n = collatzStep^[b] k := by
  obtain ⟨s, _, hs, hvalid⟩ := stepFor (n%6561) hclass
  rcases hdiv with he | ho
  · have hd : (2:ℕ)^s.evenShift ∣ (2:ℕ)^486 := pow_dvd_pow 2 hvalid.2.2.2.1
    exact matchEven n hn s hs.symm hvalid (hd.trans he)
  · have hb : s.oddShift+1 ≤ 1189 := Nat.succ_le_succ hvalid.2.2.2.2.2.2.2.2.1
    have hd : (2:ℕ)^(s.oddShift+1) ∣ (2:ℕ)^1189 := pow_dvd_pow 2 hb
    exact matchOdd n s hs.symm hvalid (hd.trans ho)

