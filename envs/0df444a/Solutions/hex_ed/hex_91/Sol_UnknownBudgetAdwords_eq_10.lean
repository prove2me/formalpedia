-- Prove2me | solution 1 for UnknownBudgetAdwords.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:02:52.618395+00:00
-- url     : https://prove2.me/submissions/53803d06-1d47-4e6c-8558-8c69eb8b1094

import Theorems.hex_65.hex_5e.Thm_UnknownBudgetAdwords_eq_13

open MehtaOnlineAdAllocation.MSVV
open StochasticRewardMatching.Decomposable (Seeds unitSeeds maxWithZero)
open UnknownBudgetAdwords

noncomputable section
set_option autoImplicit false

-- Each pass can charge a resource at most its remaining budget.
private theorem passes_preserve_budget {N : ℕ} (β : ℝ) (b : Fin N → ℝ) (Y : Seeds N)
    (j : Fin N) (hb : 0 ≤ b j) (n : ℕ) (R : Fin N → ℝ) (a : ℝ) (hR : 0 ≤ R j) :
    0 ≤ R j - b j * fractionTo (passes β b Y n R a) a 1 j := by
  induction n generalizing R a with
  | zero => simpa [passes, fractionTo] using hR
  | succ n ih =>
    by_cases ha : a < 1
    · cases hk : fChoice β b Y R with
      | none => simpa [passes, ha, hk, fractionTo] using hR
      | some k =>
        let d := min (1 - a) (R k / b k)
        let R' := Function.update R k (R k - b k * d)
        simp only [passes, if_pos ha, hk, fractionTo]
        change 0 ≤ R j - b j * ((if k = j then max 0 (min d (1 - a)) else 0) +
          fractionTo (passes β b Y n R' (a + d)) (a + d) 1 j)
        by_cases hkj : k = j
        · subst k
          have hd : 0 ≤ d := le_min (sub_nonneg.mpr ha.le) (div_nonneg hR hb)
          have hcharge : b j * d ≤ R j := by
            rcases hb.eq_or_lt with hzero | hpos
            · simpa [← hzero] using hR
            · rw [mul_comm]
              exact (le_div_iff₀ hpos).mp (min_le_right _ _)
          have hR' : 0 ≤ R' j := by
            simpa [R'] using sub_nonneg.mpr hcharge
          have htail := ih R' (a + d) hR'
          simp only [R', Function.update_self] at htail
          simp only [if_true, min_eq_left (show d ≤ 1 - a from min_le_left _ _), max_eq_right hd]
          rwa [mul_add, ← sub_sub]
        · have hsame : R' j = R j := Function.update_of_ne (Ne.symm hkj) _ _
          simpa only [if_neg hkj, zero_add, hsame] using ih R' (a + d) (by simpa only [hsame] using hR)
    · simpa [passes, ha, fractionTo] using hR

private theorem remBefore_nonneg {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (j : Fin N) (t : ℕ) : 0 ≤ remBefore I β Y t j := by
  induction t with
  | zero => exact (I.budget_pos j).le
  | succ t ih =>
    by_cases ht : t < M
    · rw [remBefore, dif_pos ht]
      exact passes_preserve_budget β (fun k => I.bid k ⟨t, ht⟩) Y j
        (I.bid_nonneg j ⟨t, ht⟩) N _ 0 ih
    · simpa only [remBefore, dif_neg ht] using ih

private theorem prefix_succ {M : ℕ} (t : Fin M) :
    Finset.univ.filter (fun v : Fin M => v.val < t.val + 1) =
      insert t (Finset.univ.filter (fun v : Fin M => v.val < t.val)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases hv : v.val < t.val
    · exact Or.inr hv
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | h) <;> omega

-- Relate the recursive budget state to the sum of charges on the prefix.
private theorem remBefore_eq {N M : ℕ} (I : Instance N M) (β : ℝ) (Y : Seeds N)
    (j : Fin N) (t : ℕ) (ht : t ≤ M) :
    remBefore I β Y t j = I.budget j - fUsedBefore I β Y j t := by
  induction t with
  | zero => simp [remBefore, fUsedBefore]
  | succ t ih =>
    have hv : t < M := by omega
    let v : Fin M := ⟨t, hv⟩
    simp only [remBefore, dif_pos hv, ih hv.le]
    change I.budget j - fUsedBefore I β Y j t - I.bid j v * delta I β Y j v = _
    conv_rhs => rw [fUsedBefore, ← show v.val + 1 = t + 1 from rfl, prefix_succ,
      Finset.sum_insert (by simp : v ∉ Finset.univ.filter fun w : Fin M => w.val < v.val)]
    unfold fUsedBefore
    ring

private theorem maxWithZero_nonneg (xs : List ℝ) : 0 ≤ maxWithZero xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact le_max_of_le_right ih

theorem solution {N M : ℕ} (I : Instance N M) (β : ℝ) (hβ : 0 < β) (Y : Seeds N)
    (hY : unitSeeds Y) (hT : TieFree I β Y) (i : Fin N) :
    fUsed (augment I) β Y i ≤ (augment I).budget i / I.budget i *
      spend I (gpgAlloc I β Y) i M := by
  have hspent_le : spend I (gpgAlloc I β Y) i M ≤ I.budget i := min_le_left _ _
  rcases hspent_le.eq_or_lt with hfull | hpartial
  · rw [hfull, div_mul_cancel₀ _ (I.budget_pos i).ne']
    have hR := remBefore_nonneg (augment I) β Y i M
    rw [remBefore_eq (augment I) β Y i M le_rfl] at hR
    exact sub_nonneg.mp hR
  · have hcouple := eq_13 I β hβ Y hY hT i M le_rfl
    change max 0 (I.budget i - spend I (gpgAlloc I β Y) i M) ≤
      max 0 (I.budget i - fUsed (augment I) β Y i) at hcouple
    have hremaining := sub_pos.mpr hpartial
    rw [max_eq_right hremaining.le] at hcouple
    have hfremaining := (lt_max_iff.mp (hremaining.trans_le hcouple)).resolve_left (lt_irrefl 0)
    rw [max_eq_right hfremaining.le] at hcouple
    have hfactor : 1 ≤ (augment I).budget i / I.budget i := by
      apply (le_div_iff₀ (I.budget_pos i)).2
      simpa [augment] using maxWithZero_nonneg (List.ofFn fun t : Fin M => I.bid i t)
    have hspent_nonneg : 0 ≤ spend I (gpgAlloc I β Y) i M := by
      exact le_min (I.budget_pos i).le (Finset.sum_nonneg fun t _ => I.bid_nonneg i t)
    calc
      fUsed (augment I) β Y i ≤ spend I (gpgAlloc I β Y) i M := by linarith only [hcouple]
      _ = 1 * spend I (gpgAlloc I β Y) i M := (one_mul _).symm
      _ ≤ (augment I).budget i / I.budget i * spend I (gpgAlloc I β Y) i M :=
        mul_le_mul_of_nonneg_right hfactor hspent_nonneg
