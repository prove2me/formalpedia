-- Prove2me | solution 1 for AutobidInapprox.irrational_equilibrium_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:45:51.829481+00:00
-- url     : https://prove2.me/submissions/126e9391-9586-4788-b7ac-5fafb70daa71

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

open AutobidInapprox

theorem solution :
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsEquilibrium ![(5 + √5) / 2, (5 + √5) / 4]
        ![![1, (3 - √5) / 2, 0], ![0, (√5 - 1) / 2, 1]] := by
  set I : Instance (Fin 2) (Fin 3) := ⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ with hI
  set m : Fin 2 → ℝ := ![(5 + √5) / 2, (5 + √5) / 4] with hmdef
  set x : Fin 2 → Fin 3 → ℝ := ![![1, (3 - √5) / 2, 0], ![0, (√5 - 1) / 2, 1]] with hxdef
  have hs5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs2 : 2 < √5 := by nlinarith
  have hs3 : √5 < 3 := by nlinarith
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, hI]
  have hprice : ∀ i j, I.price m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j; unfold Instance.price; rw [heff, hho]
    exact max_eq_right (le_max_right _ _)
  have hm0 : m 0 = (5 + √5) / 2 := rfl
  have hm1 : m 1 = (5 + √5) / 4 := rfl
  have hb00 : I.bid m 0 0 = (5 + √5) / 2 := by simp [Instance.bid, hI, hmdef]
  have hb01 : I.bid m 0 1 = (5 + √5) / 2 := by simp [Instance.bid, hI, hmdef]
  have hb02 : I.bid m 0 2 = 0 := by simp [Instance.bid, hI, hmdef]
  have hb10 : I.bid m 1 0 = 0 := by simp [Instance.bid, hI, hmdef]
  have hb11 : I.bid m 1 1 = (5 + √5) / 2 := by simp [Instance.bid, hI, hmdef]; ring
  have hb12 : I.bid m 1 2 = (5 + √5) / 4 := by simp [Instance.bid, hI, hmdef]
  have p00 : I.price m 0 0 = 0 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb10]; simp
  have p01 : I.price m 0 1 = (5 + √5) / 2 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb11]; exact max_eq_left (by linarith)
  have p02 : I.price m 0 2 = (5 + √5) / 4 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb12]; exact max_eq_left (by linarith)
  have p10 : I.price m 1 0 = (5 + √5) / 2 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb00]; exact max_eq_left (by linarith)
  have p11 : I.price m 1 1 = (5 + √5) / 2 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb01]; exact max_eq_left (by linarith)
  have p12 : I.price m 1 2 = 0 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb02]; simp
  have hv : I.val = ![![1, 1, 0], ![0, 2, 1]] := rfl
  have hMv : I.M = 4 := rfl
  have hsumA : ∑ j, x 0 j * I.price m 0 j = ∑ j, x 0 j * I.val 0 j := by
    simp only [Fin.sum_univ_three, p00, p01, p02, hv, hxdef]
    simp; nlinarith
  have hsumB : ∑ j, x 1 j * I.price m 1 j = ∑ j, x 1 j * I.val 1 j := by
    simp only [Fin.sum_univ_three, p10, p11, p12, hv, hxdef]
    simp; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hMv, hmdef] <;> constructor <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hxdef] <;> constructor <;> linarith
  · intro i j hpos
    rw [heff]
    fin_cases i <;> fin_cases j
    · refine ⟨fun i' => ?_, by show (0:ℝ) ≤ I.bid m 0 0; rw [hb00]; linarith⟩
      fin_cases i'
      · exact le_rfl
      · show I.bid m 1 0 ≤ I.bid m 0 0; rw [hb10, hb00]; linarith
    · refine ⟨fun i' => ?_, by show (0:ℝ) ≤ I.bid m 0 1; rw [hb01]; linarith⟩
      fin_cases i'
      · exact le_rfl
      · show I.bid m 1 1 ≤ I.bid m 0 1; rw [hb11, hb01]
    · simp [hxdef] at hpos
    · simp [hxdef] at hpos
    · refine ⟨fun i' => ?_, by show (0:ℝ) ≤ I.bid m 1 1; rw [hb11]; linarith⟩
      fin_cases i'
      · show I.bid m 0 1 ≤ I.bid m 1 1; rw [hb11, hb01]
      · exact le_rfl
    · refine ⟨fun i' => ?_, by show (0:ℝ) ≤ I.bid m 1 2; rw [hb12]; linarith⟩
      fin_cases i'
      · show I.bid m 0 2 ≤ I.bid m 1 2; rw [hb02, hb12]; linarith
      · exact le_rfl
  · intro j
    have hsum : ∑ i, x i j = 1 := by
      rw [Fin.sum_univ_two]; fin_cases j <;> simp [hxdef] <;> ring
    rw [hsum]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl 1)⟩
  · intro i; fin_cases i
    · exact hsumA.le
    · exact hsumB.le
  · intro i _; fin_cases i
    · exact hsumA.symm
    · exact hsumB.symm
