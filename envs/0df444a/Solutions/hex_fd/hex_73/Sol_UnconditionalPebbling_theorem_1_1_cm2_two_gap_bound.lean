-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_1_cm2_two_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:00:09.894404+00:00
-- url     : https://prove2.me/submissions/ce034131-7cf5-478a-9047-1e53feaf0cc2

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_79.hex_8e.Thm_UnconditionalPebbling_natSum_le_of_le

open UnconditionalPebbling

theorem solution (m : Nat) (occ gapStart : Nat → Bool)
    (hdisj0 : ∀ i, i < m → gapStart i = true → occ i = false)
    (hdisj1 : ∀ i, i < m → gapStart i = true → occ ((i + 1) % m) = false)
    (hsep : ∀ i, i < m → gapStart i = true → gapStart ((i + 1) % m) = false) :
    natSum m (fun i => if occ i then 1 else 0) +
      2 * natSum m (fun i => if gapStart i then 1 else 0) ≤ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [natSum]
  · -- Each index `i < m` receives weight `1` if `occ i`, `1` if `gapStart i`, and `1` if `gapStart ((i + m - 1) % m)`!
    -- These three Boolean indicators are pairwise disjoint, so their sum at every `i < m` is `≤ 1`!
    let prev (i : Nat) : Nat := if i = 0 then m - 1 else i - 1
    have hprev_lt : ∀ i, i < m → prev i < m := by
      intro i hi; dsimp only [prev]
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]; omega
    have hprev_succ : ∀ i, i < m → (prev i + 1) % m = i := by
      intro i hi; dsimp only [prev]
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, Nat.mod_self]
      · simp only [h0, ↓reduceIte]
        have h1 : i - 1 + 1 = i := by omega
        rw [h1, Nat.mod_eq_of_lt hi]
    have hpt : ∀ i, i < m →
        (if occ i then 1 else 0) + (if gapStart i then 1 else 0) +
        (if gapStart (prev i) then 1 else 0) ≤ 1 := by
      intro i hi
      cases ho : occ i <;> cases hg : gapStart i <;> cases hp : gapStart (prev i)
      · decide
      · decide
      · decide
      · have hcontra := hsep (prev i) (hprev_lt i hi) hp
        rw [hprev_succ i hi, hg] at hcontra; cases hcontra
      · decide
      · have hcontra := hdisj1 (prev i) (hprev_lt i hi) hp
        rw [hprev_succ i hi, ho] at hcontra; cases hcontra
      · have hcontra := hdisj0 i hi hg
        rw [ho] at hcontra; cases hcontra
      · have hcontra := hdisj0 i hi hg
        rw [ho] at hcontra; cases hcontra
    have hsum_le :
        natSum m (fun i => if occ i then 1 else 0) +
        natSum m (fun i => if gapStart i then 1 else 0) +
        natSum m (fun i => if gapStart (prev i) then 1 else 0) ≤ m := by
      have hm_eq : ∀ q, natSum q (fun _ => 1) = q := by
        intro q; induction q with
        | zero => rfl
        | succ k ih => simp [natSum, ih]
      rw [← natSum_add, ← natSum_add]
      exact Nat.le_trans (natSum_le_of_le hpt) (Nat.le_of_eq (hm_eq m))
    have hshift : natSum m (fun i => if gapStart (prev i) then 1 else 0) =
        natSum m (fun i => if gapStart i then 1 else 0) := by
      cases m with
      | zero => exact False.elim (hm0 rfl)
      | succ k =>
        have hsplit0 : ∀ p (g : Nat → Nat),
            natSum (p + 1) g = g 0 + natSum p (fun i => g (i + 1)) := by
          intro p
          induction p with
          | zero => intro g; simp [natSum]
          | succ q ihq =>
            intro g
            have hq := ihq g
            simp only [natSum] at hq ⊢
            omega
        rw [hsplit0 k]
        have h0 : prev 0 = k := by simp [prev]
        rw [h0]
        have htail : natSum k (fun i => if gapStart (prev (i + 1)) then 1 else 0) =
            natSum k (fun i => if gapStart i then 1 else 0) := by
          apply natSum_congr; intro i _
          have : prev (i + 1) = i := by simp [prev]
          rw [this]
        rw [htail]
        simp only [natSum]; omega
    rw [hshift] at hsum_le
    omega
