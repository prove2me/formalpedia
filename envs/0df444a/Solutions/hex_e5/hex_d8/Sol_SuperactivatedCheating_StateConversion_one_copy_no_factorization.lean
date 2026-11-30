-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.one_copy_no_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:57:31.637334+00:00
-- url     : https://prove2.me/submissions/4057e288-45da-4705-8bdc-73869ab51ab7

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC

namespace SuperactivatedCheating.StateConversion.OneCopyAux

open SuperactivatedCheating.StateConversion

lemma count_map_univ {ι : Type*} [Fintype ι] (f : ι → ℝ) (x : ℝ) :
    Multiset.count x (Finset.univ.val.map f) = ∑ y, if x = f y then 1 else 0 := by
  classical
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]

lemma count_vtensor {d : ℕ} (s : Fin d → ℝ) (x y z : ℝ) (hy : y = 3 * x) (hz : z = 3 * x / 2) :
    Multiset.count x (Finset.univ.val.map (vtensor qWit s)) =
      (∑ m, if s m = y then 1 else 0) + ∑ m, if s m = z then 1 else 0 := by
  rw [count_map_univ, Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [vtensor, qWit, Matrix.cons_val_zero]
    constructor <;> intro h <;> subst hy <;> linarith
  · refine Finset.sum_congr rfl fun m _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [vtensor, qWit, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> intro h <;> subst hz <;> linarith

lemma count_pWit (x : ℝ) :
    Multiset.count x (Finset.univ.val.map pWit) = ∑ i : Fin 12, if x = pWit i then 1 else 0 :=
  count_map_univ pWit x

end SuperactivatedCheating.StateConversion.OneCopyAux

open SuperactivatedCheating.StateConversion SuperactivatedCheating.StateConversion.OneCopyAux in
theorem solution (d : ℕ) (s : Fin d → ℝ) (hs : IsProbVec s) :
    ¬ EqUpToPerm pWit (vtensor qWit s) := by
  intro h
  have key : ∀ x : ℝ, x ≠ 0 →
      Multiset.count x (Finset.univ.val.map pWit) =
        Multiset.count x (Finset.univ.val.map (vtensor qWit s)) := by
    intro x hx
    have := congrArg (Multiset.count x) h
    simpa [Multiset.count_filter_of_pos, hx] using this
  set c : ℝ → ℕ := fun v => ∑ m, if s m = v then 1 else 0 with hc
  have e : ∀ x y z : ℝ, x ≠ 0 → y = 3 * x → z = 3 * x / 2 →
      Multiset.count x (Finset.univ.val.map pWit) = c y + c z := by
    intro x y z hx hy hz
    rw [key x hx, count_vtensor s x y z hy hz]
  have e0 := e (1 / 402) (1 / 134) (1 / 268) (by norm_num) (by norm_num) (by norm_num)
  have e1 := e (1 / 201) (1 / 67) (1 / 134) (by norm_num) (by norm_num) (by norm_num)
  have e2 := e (2 / 201) (2 / 67) (1 / 67) (by norm_num) (by norm_num) (by norm_num)
  have e3 := e (4 / 201) (4 / 67) (2 / 67) (by norm_num) (by norm_num) (by norm_num)
  have e4 := e (8 / 201) (8 / 67) (4 / 67) (by norm_num) (by norm_num) (by norm_num)
  simp only [count_pWit, Fin.sum_univ_succ, Fin.sum_univ_zero, pWit, Matrix.cons_val_succ, Matrix.cons_val_zero] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  omega
