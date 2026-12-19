-- Prove2me | solution 1 for AutobidInapprox.approx_poa_cap_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:11:16.013479+00:00
-- url     : https://prove2.me/submissions/f49348cc-44fe-47f8-b79d-061e29179859

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ IsAllocation y ∧
      I.welfare x = (1 - β) * M ∧ I.welfare y = (2 - β) * M - (1 - β) ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) = -(β * M) ∧
      ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) = 0 ∧
      I.M * I.welfare y + (I.M - 1 + β) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) =
        (2 * I.M - 1 + β) * I.welfare x + β * (I.M - 1 + β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have h1b : 0 < 1 - β := by linarith
  have hM1 : 0 ≤ M - 1 := by linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 - β, (1 - β) * (M - 1)], ![M, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![M, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let y : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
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
  have h00 : I.highestOther m 0 0 = M := by
    rw [hho]; simp [Instance.bid, m, I]; linarith
  have h01 : I.highestOther m 0 1 = 0 := by
    rw [hho]; simp [Instance.bid, m, I]
  have hWx : I.welfare x = (1 - β) * M := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]; ring
  have hWy : I.welfare y = (2 - β) * M - (1 - β) := by
    simp [Instance.welfare, Fin.sum_univ_two, y, I]; ring
  have hcs : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) = -(β * M) := by
    rw [Fin.sum_univ_two]
    have e1 : (if m 1 = I.M then ∑ j, x 1 j * (I.val 1 j - I.highestOther m 1 j) else 0) = 0 := by
      split_ifs <;> simp [x]
    rw [e1, if_pos (show m 0 = I.M from rfl)]
    simp [Fin.sum_univ_two, x, h00, h01, I]; ring
  have hnc : ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) = 0 := by
    rw [Fin.sum_univ_two, if_pos (show m 0 = I.M from rfl)]
    split_ifs <;> simp [x]
  refine ⟨I, m, x, y, rfl, ⟨?_, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hWx, hWy, hcs, hnc, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> nlinarith
  · intro i; fin_cases i <;> simp [m, I] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, m, I] <;>
      (first | nlinarith | (have hp : 0 ≤ M * ((1 - β) * (M - 1)) := by positivity
                            have hq : 0 ≤ M * (1 - β) := by positivity
                            nlinarith))
  · intro j; fin_cases j <;> simp [x, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_two, x, h00, h01, I]; nlinarith
    · simp [Fin.sum_univ_two, x]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [Fin.sum_univ_two, x]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [y]
  · intro j; fin_cases j <;> simp [y, Fin.sum_univ_two]
  · rw [hWx, hWy, hcs, hnc]; show M * _ + (M - 1 + β) * _ = (2 * M - 1 + β) * _ + β * (M - 1 + β) * 0; ring
