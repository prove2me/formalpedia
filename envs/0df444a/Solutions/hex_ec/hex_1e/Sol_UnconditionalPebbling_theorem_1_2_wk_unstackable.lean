-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_wk_unstackable
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:05:01.258739+00:00
-- url     : https://prove2.me/submissions/346f7d0f-effa-4dbc-9112-7c73f1281254

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_a8.hex_d0.Thm_UnconditionalPebbling_firstPos_eq_of_stackedAt
import Theorems.hex_72.hex_ac.Thm_UnconditionalPebbling_firstPos_spec
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single
import Theorems.hex_70.hex_75.Thm_UnconditionalPebbling_theorem_1_2_path_mod3_invariant
import Theorems.hex_9d.hex_f6.Thm_UnconditionalPebbling_theorem_1_2_phi0_firstPos_invariant
import Theorems.hex_b7.hex_83.Thm_UnconditionalPebbling_total_of_stackedAt

open UnconditionalPebbling

theorem solution (k : Nat) (hk : 4 ≤ k) :
    total k (wkCfg k) = 2 ^ k - 4 ∧ ¬ ∃ cf, PebReach (pathGraph k) (wkCfg k) cf ∧ IsStacked k cf := by
  have hpow16 : 16 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    exact this
  have htot : total k (wkCfg k) = 2 ^ k - 4 := by
    unfold total
    have hEq : natSum k (wkCfg k) =
        natSum k (fun i => (if i = 0 then 1 else 0) + (if i = k - 2 then 2 else 0) + (if i = k - 1 then 2 ^ k - 7 else 0)) := by
      apply natSum_congr; intro i _
      by_cases h0 : i = 0
      · subst h0; simp [wkCfg, show (0 : Nat) ≠ k - 2 by omega, show (0 : Nat) ≠ k - 1 by omega]
      · by_cases h2 : i = k - 2
        · subst h2; simp [wkCfg, h0, show k - 2 ≠ k - 1 by omega]
        · by_cases h1 : i = k - 1
          · subst h1; simp [wkCfg, h0, h2]
          · simp [wkCfg, h0, h2, h1]
    rw [hEq, natSum_add, natSum_add,
        natSum_single k 0 1 (by omega),
        natSum_single k (k - 2) 2 (by omega),
        natSum_single k (k - 1) (2 ^ k - 7) (by omega)]
    omega
  refine ⟨htot, ?_⟩
  rintro ⟨cf, hreach, ⟨z, hzlt, hcz1, hz0⟩⟩
  -- 1. Compute `bipMod3 k (wkCfg k) % 3 = 0`!
  have hmod3_pow : ∀ m, (2 ^ m) % 3 = if m % 2 = 0 then 1 else 2 := by
    intro m; induction m with
    | zero => decide
    | succ p ih =>
      rw [Nat.pow_succ]
      by_cases hp : p % 2 = 0
      · have hp1 : (p + 1) % 2 ≠ 0 := by omega
        simp only [hp, hp1, ↓reduceIte] at ih ⊢; omega
      · have hp1 : (p + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte] at ih ⊢; omega
  have hmod0 : bipMod3 k (wkCfg k) % 3 = 0 := by
    unfold bipMod3
    have hEq : natSum k (fun i => (if i % 2 = 0 then 1 else 2) * wkCfg k i) =
        natSum k (fun i =>
          (if i = 0 then 1 else 0) +
          (if i = k - 2 then (if (k - 2) % 2 = 0 then 1 else 2) * 2 else 0) +
          (if i = k - 1 then (if (k - 1) % 2 = 0 then 1 else 2) * (2 ^ k - 7) else 0)) := by
      apply natSum_congr; intro i _
      by_cases h0 : i = 0
      · subst h0; simp [wkCfg, show (0 : Nat) ≠ k - 2 by omega, show (0 : Nat) ≠ k - 1 by omega]
      · by_cases h2 : i = k - 2
        · subst h2; simp [wkCfg, h0, show k - 2 ≠ k - 1 by omega]
        · by_cases h1 : i = k - 1
          · subst h1; simp [wkCfg, h0, h2]
          · simp [wkCfg, h0, h2, h1]
    rw [hEq, natSum_add, natSum_add,
        natSum_single k 0 1 (by omega),
        natSum_single k (k - 2) _ (by omega),
        natSum_single k (k - 1) _ (by omega)]
    have hpk := hmod3_pow k
    by_cases hke : k % 2 = 0
    · have he2 : (k - 2) % 2 = 0 := by omega
      have he1 : (k - 1) % 2 ≠ 0 := by omega
      simp only [hke, he2, he1, ↓reduceIte] at hpk ⊢; omega
    · have he2 : (k - 2) % 2 ≠ 0 := by omega
      have he1 : (k - 1) % 2 = 0 := by omega
      simp only [hke, he2, he1, ↓reduceIte] at hpk ⊢; omega
  have hmodf := theorem_1_2_path_mod3_invariant hreach
  have hmodcf : bipMod3 k cf = (if z % 2 = 0 then 1 else 2) * cf z := by
    unfold bipMod3
    rw [natSum_congr (g := fun i => if i = z then (if z % 2 = 0 then 1 else 2) * cf z else 0) (fun i hi => by
      by_cases hiz : i = z
      · subst hiz; simp
      · simp [hiz, hz0 i hi hiz])]
    exact natSum_single k z _ hzlt
  have hcz3 : 3 ≤ cf z := by
    rw [hmodcf, hmod0] at hmodf
    by_cases hze : z % 2 = 0 <;> simp only [hze, ↓reduceIte] at hmodf <;> omega
  -- 2. Compute `phi0Scaled k (wkCfg k) = 3 * 2^(k-1) - 3` and `firstPos k (wkCfg k) = 0`!
  have hphi0 : phi0Scaled k (wkCfg k) = 3 * 2 ^ (k - 1) - 3 := by
    unfold phi0Scaled
    have hEq : natSum k (fun i => 2 ^ (k - 1 - i) * wkCfg k i) =
        natSum k (fun i =>
          (if i = 0 then 2 ^ (k - 1) else 0) +
          (if i = k - 2 then 4 else 0) +
          (if i = k - 1 then 2 ^ k - 7 else 0)) := by
      apply natSum_congr; intro i _
      by_cases h0 : i = 0
      · subst h0; simp [wkCfg, show (0 : Nat) ≠ k - 2 by omega, show (0 : Nat) ≠ k - 1 by omega]
      · by_cases h2 : i = k - 2
        · subst h2
          have he : k - 1 - (k - 2) = 1 := by omega
          simp [wkCfg, h0, show k - 2 ≠ k - 1 by omega, he]
        · by_cases h1 : i = k - 1
          · subst h1; simp [wkCfg, h0, h2]
          · simp [wkCfg, h0, h2, h1]
    rw [hEq, natSum_add, natSum_add,
        natSum_single k 0 _ (by omega),
        natSum_single k (k - 2) 4 (by omega),
        natSum_single k (k - 1) (2 ^ k - 7) (by omega)]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    omega
  have hfp0 : firstPos k (wkCfg k) = 0 := by
    obtain ⟨_, _, hf0⟩ := firstPos_spec k (by omega) (wkCfg k) (by omega)
    by_cases hpos : 0 < firstPos k (wkCfg k)
    · have := hf0 0 hpos; simp [wkCfg] at this
    · omega
  have hfpf : firstPos k cf = z := firstPos_eq_of_stackedAt ⟨hzlt, hcz1, hz0⟩
  have hphif : phi0Scaled k cf = 2 ^ (k - 1 - z) * cf z := by
    unfold phi0Scaled
    rw [natSum_congr (g := fun i => if i = z then 2 ^ (k - 1 - z) * cf z else 0) (fun i hi => by
      by_cases hiz : i = z
      · subst hiz; simp
      · simp [hiz, hz0 i hi hiz])]
    exact natSum_single k z _ hzlt
  have hinv := theorem_1_2_phi0_firstPos_invariant (by omega : 1 ≤ k) hreach (by rw [total_of_stackedAt ⟨hzlt, hcz1, hz0⟩]; exact hcz1)
  rw [hphi0, hfp0, hphif, hfpf, Nat.sub_zero, Nat.sub_self] at hinv
  have hpow_le : 2 ^ (k - 1 - z) ≤ 2 ^ (k - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hmul_ge : 3 * 2 ^ (k - 1 - z) ≤ 2 ^ (k - 1 - z) * cf z := by
    have : 3 * 2 ^ (k - 1 - z) = 2 ^ (k - 1 - z) * 3 := Nat.mul_comm _ _
    rw [this]; exact Nat.mul_le_mul_left _ hcz3
  have h2pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  omega
