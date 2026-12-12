-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_two_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:13:46.164016+00:00
-- url     : https://prove2.me/submissions/492baf8b-e30c-4917-ba55-d1d60666b95c

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_99.hex_33.Thm_SandpileSharpHessianExt_sumFin_single_nonzero

open SandpileSharpHessianExt

theorem solution {n : Nat} (f : Fin n → Int) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : sumFin n f = f i + f j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFin]
    by_cases hi : i.val < m
    · by_cases hj : j.val < m
      · have hne_i : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i := by
          intro h; have hv : m = i.val := congrArg Fin.val h; omega
        have hne_j : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
          intro h; have hv : m = j.val := congrArg Fin.val h; omega
        have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hf _ hne_i hne_j
        have hij' : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := by
          intro h
          have hval : i.val = j.val := congrArg (fun x : Fin m => x.val) h
          exact hij (Fin.ext hval)
        have hrec := ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij' (by
          intro k hki hkj
          apply hf
          · intro h; have hv : k.val = i.val := congrArg Fin.val h; exact hki (Fin.ext hv)
          · intro h; have hv : k.val = j.val := congrArg Fin.val h; exact hkj (Fin.ext hv))
        have hfi : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (m + 1)) = i := Fin.ext rfl
        have hfj : (⟨j.val, Nat.lt_succ_of_lt hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
        rw [hfi, hfj] at hrec
        omega
      · have hjLt := j.isLt
        have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change j.val = m; omega)
        have hrec := sumFin_single_nonzero (fun k : Fin m => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨i.val, hi⟩ (by
          intro k hki
          apply hf
          · intro h; have hv : k.val = i.val := congrArg Fin.val h; exact hki (Fin.ext hv)
          · intro h
            have hval : k.val = j.val := congrArg Fin.val h
            have hklt := k.isLt
            have hjval : j.val = m := congrArg Fin.val hjeq
            omega)
        have hfi : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (m + 1)) = i := Fin.ext rfl
        rw [hfi] at hrec
        rw [hrec, ← hjeq]
    · have hiLt := i.isLt
      have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.val = m; omega)
      have hj : j.val < m := by
        have hjLt := j.isLt
        by_cases hjm : j.val = m
        · exfalso
          apply hij
          apply Fin.ext
          have hival : i.val = m := congrArg Fin.val hieq
          omega
        · omega
      have hrec := sumFin_single_nonzero (fun k : Fin m => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨j.val, hj⟩ (by
        intro k hkj
        apply hf
        · intro h
          have hval : k.val = i.val := congrArg Fin.val h
          have hklt := k.isLt
          have hival : i.val = m := congrArg Fin.val hieq
          omega
        · intro h; have hv : k.val = j.val := congrArg Fin.val h; exact hkj (Fin.ext hv))
      have hfj : (⟨j.val, Nat.lt_succ_of_lt hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [hfj] at hrec
      rw [hrec, ← hieq]
      omega
