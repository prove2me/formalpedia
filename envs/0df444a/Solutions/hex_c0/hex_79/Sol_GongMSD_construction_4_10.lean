-- Prove2me | solution 1 for GongMSD.construction_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T08:50:02.754582+00:00
-- url     : https://prove2.me/submissions/ff5f04e8-8c07-4b83-afcc-557f1006db4c

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
namespace GongMSD

theorem g410_row0 (α : BinField 3) : mat410 α 0 =
    ![α ^ 2, α ^ 4, α ^ 6, α ^ 8, α ^ 10, α ^ 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7] <;> ring

theorem g410_row1 (α : BinField 3) : mat410 α 1 =
    ![0, 0, 0, 0, 0, 0, 0, α ^ 2, α ^ 4, α ^ 6, α ^ 8, α ^ 10, α ^ 12, 1, 0, 0, 0, 0, 0, 0, 0] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7] <;> ring

theorem g410_row2 (α : BinField 3) : mat410 α 2 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, α ^ 2, α ^ 4, α ^ 6, α ^ 8, α ^ 10, α ^ 12, 1] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7] <;> ring

theorem g410_row3 (α : BinField 3) : mat410 α 3 =
    ![0, 0, 0, 0, 0, 0, 0, α ^ 1, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1, 1, 1, 1, 1, 1, 1, 1] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7]

theorem g410_row4 (α : BinField 3) : mat410 α 4 =
    ![1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, α ^ 1, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7]

theorem g410_row5 (α : BinField 3) : mat410 α 5 =
    ![α ^ 1, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  funext c
  fin_cases c <;> simp [mat410, points410, points7]

theorem g410_mat (α : BinField 3) : mat410 α =
    ![mat410 α 0, mat410 α 1, mat410 α 2, mat410 α 3, mat410 α 4, mat410 α 5] := by
  funext a
  fin_cases a <;> rfl

theorem g410_xgen (α : BinField 3) (hα : α ^ 3 = α + 1) : IsXGenerator (mat410 α) 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e6 := congrFun hg 6
  have e7 := congrFun hg 7
  have e8 := congrFun hg 8
  have e13 := congrFun hg 13
  have e14 := congrFun hg 14
  have e15 := congrFun hg 15
  have e20 := congrFun hg 20
  simp [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5, Fin.sum_univ_succ] at e0 e1 e6 e7 e8 e13 e14 e15 e20
  intro i
  fin_cases i <;> simp <;> grind

theorem g410_eq41_0_0 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_0_1 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_0_2 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_0_3 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_0_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_0_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 0 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (0 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (0 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (0 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_1_0 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_1_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_1_2 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_1_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_1_4 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_1_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 1 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (1 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (1 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (1 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_2_0 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_2_1 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_2_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_2_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_2_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_2_5 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 2 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (2 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (2 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (2 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_3_0 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_3_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_3_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_3_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_3_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_3_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 3 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (3 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (3 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (3 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_4_0 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_4_1 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_4_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_4_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_4_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_4_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 4 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (4 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (4 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (4 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_5_0 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 0 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 0 ∧ (0 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_5_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 1 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 1 ∧ (1 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_5_2 (α : BinField 3) (_hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 2 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 2 ∧ (2 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ]

theorem g410_eq41_5_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 3 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 3 ∧ (3 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_5_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 4 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 4 ∧ (4 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41_5_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (c : Fin 6) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat410 α 5 i ^ 4 * mat410 α 5 i ^ 2 * mat410 α c i =
      if (5 : Fin 6) = 5 ∧ (5 : Fin 6) = c ∧ (5 : Fin 6).val < 3 then (fun _ => (1 : BinField 3)) (5 : Fin 6) else 0 := by
  rw [g410_mat, g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5]
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> grind

theorem g410_eq41 (α : BinField 3) (hα : α ^ 3 = α + 1) : Eq41 (mat410 α) 3 := by
  intro a b c
  fin_cases a <;> fin_cases b
  · exact g410_eq41_0_0 α hα c
  · exact g410_eq41_0_1 α hα c
  · exact g410_eq41_0_2 α hα c
  · exact g410_eq41_0_3 α hα c
  · exact g410_eq41_0_4 α hα c
  · exact g410_eq41_0_5 α hα c
  · exact g410_eq41_1_0 α hα c
  · exact g410_eq41_1_1 α hα c
  · exact g410_eq41_1_2 α hα c
  · exact g410_eq41_1_3 α hα c
  · exact g410_eq41_1_4 α hα c
  · exact g410_eq41_1_5 α hα c
  · exact g410_eq41_2_0 α hα c
  · exact g410_eq41_2_1 α hα c
  · exact g410_eq41_2_2 α hα c
  · exact g410_eq41_2_3 α hα c
  · exact g410_eq41_2_4 α hα c
  · exact g410_eq41_2_5 α hα c
  · exact g410_eq41_3_0 α hα c
  · exact g410_eq41_3_1 α hα c
  · exact g410_eq41_3_2 α hα c
  · exact g410_eq41_3_3 α hα c
  · exact g410_eq41_3_4 α hα c
  · exact g410_eq41_3_5 α hα c
  · exact g410_eq41_4_0 α hα c
  · exact g410_eq41_4_1 α hα c
  · exact g410_eq41_4_2 α hα c
  · exact g410_eq41_4_3 α hα c
  · exact g410_eq41_4_4 α hα c
  · exact g410_eq41_4_5 α hα c
  · exact g410_eq41_5_0 α hα c
  · exact g410_eq41_5_1 α hα c
  · exact g410_eq41_5_2 α hα c
  · exact g410_eq41_5_3 α hα c
  · exact g410_eq41_5_4 α hα c
  · exact g410_eq41_5_5 α hα c

theorem g410_two_supp {F : Type*} [Field F] [DecidableEq F] (v : Fin 21 → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : Fin 21, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := h
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨0, 0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

theorem g410_pair_0 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (0 : Fin 21) < j)
    (h3 : v 0 * mat410 α 3 0 + v j * mat410 α 3 j = 0) (h4 : v 0 * mat410 α 4 0 + v j * mat410 α 4 j = 0)
    (h5 : v 0 * mat410 α 5 0 + v j * mat410 α 5 j = 0) :
    v 0 * mat410 α 0 0 + v j * mat410 α 0 j = 0 ∧ v 0 * mat410 α 1 0 + v j * mat410 α 1 j = 0 ∧
      v 0 * mat410 α 2 0 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (1 : Fin 21) < j)
    (h3 : v 1 * mat410 α 3 1 + v j * mat410 α 3 j = 0) (h4 : v 1 * mat410 α 4 1 + v j * mat410 α 4 j = 0)
    (h5 : v 1 * mat410 α 5 1 + v j * mat410 α 5 j = 0) :
    v 1 * mat410 α 0 1 + v j * mat410 α 0 j = 0 ∧ v 1 * mat410 α 1 1 + v j * mat410 α 1 j = 0 ∧
      v 1 * mat410 α 2 1 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (2 : Fin 21) < j)
    (h3 : v 2 * mat410 α 3 2 + v j * mat410 α 3 j = 0) (h4 : v 2 * mat410 α 4 2 + v j * mat410 α 4 j = 0)
    (h5 : v 2 * mat410 α 5 2 + v j * mat410 α 5 j = 0) :
    v 2 * mat410 α 0 2 + v j * mat410 α 0 j = 0 ∧ v 2 * mat410 α 1 2 + v j * mat410 α 1 j = 0 ∧
      v 2 * mat410 α 2 2 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (3 : Fin 21) < j)
    (h3 : v 3 * mat410 α 3 3 + v j * mat410 α 3 j = 0) (h4 : v 3 * mat410 α 4 3 + v j * mat410 α 4 j = 0)
    (h5 : v 3 * mat410 α 5 3 + v j * mat410 α 5 j = 0) :
    v 3 * mat410 α 0 3 + v j * mat410 α 0 j = 0 ∧ v 3 * mat410 α 1 3 + v j * mat410 α 1 j = 0 ∧
      v 3 * mat410 α 2 3 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (4 : Fin 21) < j)
    (h3 : v 4 * mat410 α 3 4 + v j * mat410 α 3 j = 0) (h4 : v 4 * mat410 α 4 4 + v j * mat410 α 4 j = 0)
    (h5 : v 4 * mat410 α 5 4 + v j * mat410 α 5 j = 0) :
    v 4 * mat410 α 0 4 + v j * mat410 α 0 j = 0 ∧ v 4 * mat410 α 1 4 + v j * mat410 α 1 j = 0 ∧
      v 4 * mat410 α 2 4 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (5 : Fin 21) < j)
    (h3 : v 5 * mat410 α 3 5 + v j * mat410 α 3 j = 0) (h4 : v 5 * mat410 α 4 5 + v j * mat410 α 4 j = 0)
    (h5 : v 5 * mat410 α 5 5 + v j * mat410 α 5 j = 0) :
    v 5 * mat410 α 0 5 + v j * mat410 α 0 j = 0 ∧ v 5 * mat410 α 1 5 + v j * mat410 α 1 j = 0 ∧
      v 5 * mat410 α 2 5 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_6 (α : BinField 3) (_hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (6 : Fin 21) < j)
    (h3 : v 6 * mat410 α 3 6 + v j * mat410 α 3 j = 0) (h4 : v 6 * mat410 α 4 6 + v j * mat410 α 4 j = 0)
    (h5 : v 6 * mat410 α 5 6 + v j * mat410 α 5 j = 0) :
    v 6 * mat410 α 0 6 + v j * mat410 α 0 j = 0 ∧ v 6 * mat410 α 1 6 + v j * mat410 α 1 j = 0 ∧
      v 6 * mat410 α 2 6 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_7 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (7 : Fin 21) < j)
    (h3 : v 7 * mat410 α 3 7 + v j * mat410 α 3 j = 0) (h4 : v 7 * mat410 α 4 7 + v j * mat410 α 4 j = 0)
    (h5 : v 7 * mat410 α 5 7 + v j * mat410 α 5 j = 0) :
    v 7 * mat410 α 0 7 + v j * mat410 α 0 j = 0 ∧ v 7 * mat410 α 1 7 + v j * mat410 α 1 j = 0 ∧
      v 7 * mat410 α 2 7 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_8 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (8 : Fin 21) < j)
    (h3 : v 8 * mat410 α 3 8 + v j * mat410 α 3 j = 0) (h4 : v 8 * mat410 α 4 8 + v j * mat410 α 4 j = 0)
    (h5 : v 8 * mat410 α 5 8 + v j * mat410 α 5 j = 0) :
    v 8 * mat410 α 0 8 + v j * mat410 α 0 j = 0 ∧ v 8 * mat410 α 1 8 + v j * mat410 α 1 j = 0 ∧
      v 8 * mat410 α 2 8 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_9 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (9 : Fin 21) < j)
    (h3 : v 9 * mat410 α 3 9 + v j * mat410 α 3 j = 0) (h4 : v 9 * mat410 α 4 9 + v j * mat410 α 4 j = 0)
    (h5 : v 9 * mat410 α 5 9 + v j * mat410 α 5 j = 0) :
    v 9 * mat410 α 0 9 + v j * mat410 α 0 j = 0 ∧ v 9 * mat410 α 1 9 + v j * mat410 α 1 j = 0 ∧
      v 9 * mat410 α 2 9 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_10 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (10 : Fin 21) < j)
    (h3 : v 10 * mat410 α 3 10 + v j * mat410 α 3 j = 0) (h4 : v 10 * mat410 α 4 10 + v j * mat410 α 4 j = 0)
    (h5 : v 10 * mat410 α 5 10 + v j * mat410 α 5 j = 0) :
    v 10 * mat410 α 0 10 + v j * mat410 α 0 j = 0 ∧ v 10 * mat410 α 1 10 + v j * mat410 α 1 j = 0 ∧
      v 10 * mat410 α 2 10 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_11 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (11 : Fin 21) < j)
    (h3 : v 11 * mat410 α 3 11 + v j * mat410 α 3 j = 0) (h4 : v 11 * mat410 α 4 11 + v j * mat410 α 4 j = 0)
    (h5 : v 11 * mat410 α 5 11 + v j * mat410 α 5 j = 0) :
    v 11 * mat410 α 0 11 + v j * mat410 α 0 j = 0 ∧ v 11 * mat410 α 1 11 + v j * mat410 α 1 j = 0 ∧
      v 11 * mat410 α 2 11 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_12 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (12 : Fin 21) < j)
    (h3 : v 12 * mat410 α 3 12 + v j * mat410 α 3 j = 0) (h4 : v 12 * mat410 α 4 12 + v j * mat410 α 4 j = 0)
    (h5 : v 12 * mat410 α 5 12 + v j * mat410 α 5 j = 0) :
    v 12 * mat410 α 0 12 + v j * mat410 α 0 j = 0 ∧ v 12 * mat410 α 1 12 + v j * mat410 α 1 j = 0 ∧
      v 12 * mat410 α 2 12 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_13 (α : BinField 3) (_hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (13 : Fin 21) < j)
    (h3 : v 13 * mat410 α 3 13 + v j * mat410 α 3 j = 0) (h4 : v 13 * mat410 α 4 13 + v j * mat410 α 4 j = 0)
    (h5 : v 13 * mat410 α 5 13 + v j * mat410 α 5 j = 0) :
    v 13 * mat410 α 0 13 + v j * mat410 α 0 j = 0 ∧ v 13 * mat410 α 1 13 + v j * mat410 α 1 j = 0 ∧
      v 13 * mat410 α 2 13 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_14 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (14 : Fin 21) < j)
    (h3 : v 14 * mat410 α 3 14 + v j * mat410 α 3 j = 0) (h4 : v 14 * mat410 α 4 14 + v j * mat410 α 4 j = 0)
    (h5 : v 14 * mat410 α 5 14 + v j * mat410 α 5 j = 0) :
    v 14 * mat410 α 0 14 + v j * mat410 α 0 j = 0 ∧ v 14 * mat410 α 1 14 + v j * mat410 α 1 j = 0 ∧
      v 14 * mat410 α 2 14 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_15 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (15 : Fin 21) < j)
    (h3 : v 15 * mat410 α 3 15 + v j * mat410 α 3 j = 0) (h4 : v 15 * mat410 α 4 15 + v j * mat410 α 4 j = 0)
    (h5 : v 15 * mat410 α 5 15 + v j * mat410 α 5 j = 0) :
    v 15 * mat410 α 0 15 + v j * mat410 α 0 j = 0 ∧ v 15 * mat410 α 1 15 + v j * mat410 α 1 j = 0 ∧
      v 15 * mat410 α 2 15 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_16 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (16 : Fin 21) < j)
    (h3 : v 16 * mat410 α 3 16 + v j * mat410 α 3 j = 0) (h4 : v 16 * mat410 α 4 16 + v j * mat410 α 4 j = 0)
    (h5 : v 16 * mat410 α 5 16 + v j * mat410 α 5 j = 0) :
    v 16 * mat410 α 0 16 + v j * mat410 α 0 j = 0 ∧ v 16 * mat410 α 1 16 + v j * mat410 α 1 j = 0 ∧
      v 16 * mat410 α 2 16 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_17 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (17 : Fin 21) < j)
    (h3 : v 17 * mat410 α 3 17 + v j * mat410 α 3 j = 0) (h4 : v 17 * mat410 α 4 17 + v j * mat410 α 4 j = 0)
    (h5 : v 17 * mat410 α 5 17 + v j * mat410 α 5 j = 0) :
    v 17 * mat410 α 0 17 + v j * mat410 α 0 j = 0 ∧ v 17 * mat410 α 1 17 + v j * mat410 α 1 j = 0 ∧
      v 17 * mat410 α 2 17 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_18 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (18 : Fin 21) < j)
    (h3 : v 18 * mat410 α 3 18 + v j * mat410 α 3 j = 0) (h4 : v 18 * mat410 α 4 18 + v j * mat410 α 4 j = 0)
    (h5 : v 18 * mat410 α 5 18 + v j * mat410 α 5 j = 0) :
    v 18 * mat410 α 0 18 + v j * mat410 α 0 j = 0 ∧ v 18 * mat410 α 1 18 + v j * mat410 α 1 j = 0 ∧
      v 18 * mat410 α 2 18 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢ <;> grind

theorem g410_pair_19 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3) (j : Fin 21)
    (hlt : (19 : Fin 21) < j)
    (h3 : v 19 * mat410 α 3 19 + v j * mat410 α 3 j = 0) (h4 : v 19 * mat410 α 4 19 + v j * mat410 α 4 j = 0)
    (h5 : v 19 * mat410 α 5 19 + v j * mat410 α 5 j = 0) :
    v 19 * mat410 α 0 19 + v j * mat410 α 0 j = 0 ∧ v 19 * mat410 α 1 19 + v j * mat410 α 1 j = 0 ∧
      v 19 * mat410 α 2 19 + v j * mat410 α 2 j = 0 := by
  simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
  fin_cases j <;> simp at hlt h3 h4 h5 ⊢
  grind

theorem g410_low (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 21 → BinField 3)
    (h3 : v ⬝ᵥ mat410 α 3 = 0) (h4 : v ⬝ᵥ mat410 α 4 = 0) (h5 : v ⬝ᵥ mat410 α 5 = 0)
    (hw : hammingNorm v ≤ 2) :
    v ⬝ᵥ mat410 α 0 = 0 ∧ v ⬝ᵥ mat410 α 1 = 0 ∧ v ⬝ᵥ mat410 α 2 = 0 := by
  obtain ⟨i, j, hij⟩ := g410_two_supp v hw
  have hsum : ∀ w : Fin 21 → BinField 3, v ⬝ᵥ w = ∑ k ∈ ({i, j} : Finset (Fin 21)), v k * w k := by
    intro w
    rw [dotProduct]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hij k hk.1 hk.2]
  rw [hsum, hsum, hsum]
  rw [hsum] at h3 h4 h5
  clear hsum hij hw
  by_cases he : i = j
  · subst he
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at h3 h4 h5 ⊢
    simp only [g410_row0, g410_row1, g410_row2, g410_row3, g410_row4, g410_row5] at h3 h4 h5 ⊢
    fin_cases i <;> simp at h3 h4 h5 ⊢ <;> grind
  · rcases lt_or_gt_of_ne he with hlt | hlt
    · rw [Finset.sum_pair he] at h3 h4 h5 ⊢
      rw [Finset.sum_pair he, Finset.sum_pair he]
      fin_cases i
      · exact g410_pair_0 α hα v j hlt h3 h4 h5
      · exact g410_pair_1 α hα v j hlt h3 h4 h5
      · exact g410_pair_2 α hα v j hlt h3 h4 h5
      · exact g410_pair_3 α hα v j hlt h3 h4 h5
      · exact g410_pair_4 α hα v j hlt h3 h4 h5
      · exact g410_pair_5 α hα v j hlt h3 h4 h5
      · exact g410_pair_6 α hα v j hlt h3 h4 h5
      · exact g410_pair_7 α hα v j hlt h3 h4 h5
      · exact g410_pair_8 α hα v j hlt h3 h4 h5
      · exact g410_pair_9 α hα v j hlt h3 h4 h5
      · exact g410_pair_10 α hα v j hlt h3 h4 h5
      · exact g410_pair_11 α hα v j hlt h3 h4 h5
      · exact g410_pair_12 α hα v j hlt h3 h4 h5
      · exact g410_pair_13 α hα v j hlt h3 h4 h5
      · exact g410_pair_14 α hα v j hlt h3 h4 h5
      · exact g410_pair_15 α hα v j hlt h3 h4 h5
      · exact g410_pair_16 α hα v j hlt h3 h4 h5
      · exact g410_pair_17 α hα v j hlt h3 h4 h5
      · exact g410_pair_18 α hα v j hlt h3 h4 h5
      · exact g410_pair_19 α hα v j hlt h3 h4 h5
      · exact absurd hlt (by simp [Fin.lt_def]; omega)
    · rw [Finset.pair_comm] at h3 h4 h5 ⊢
      rw [Finset.sum_pair (Ne.symm he)] at h3 h4 h5 ⊢
      rw [Finset.sum_pair (Ne.symm he), Finset.sum_pair (Ne.symm he)]
      fin_cases j
      · exact g410_pair_0 α hα v i hlt h3 h4 h5
      · exact g410_pair_1 α hα v i hlt h3 h4 h5
      · exact g410_pair_2 α hα v i hlt h3 h4 h5
      · exact g410_pair_3 α hα v i hlt h3 h4 h5
      · exact g410_pair_4 α hα v i hlt h3 h4 h5
      · exact g410_pair_5 α hα v i hlt h3 h4 h5
      · exact g410_pair_6 α hα v i hlt h3 h4 h5
      · exact g410_pair_7 α hα v i hlt h3 h4 h5
      · exact g410_pair_8 α hα v i hlt h3 h4 h5
      · exact g410_pair_9 α hα v i hlt h3 h4 h5
      · exact g410_pair_10 α hα v i hlt h3 h4 h5
      · exact g410_pair_11 α hα v i hlt h3 h4 h5
      · exact g410_pair_12 α hα v i hlt h3 h4 h5
      · exact g410_pair_13 α hα v i hlt h3 h4 h5
      · exact g410_pair_14 α hα v i hlt h3 h4 h5
      · exact g410_pair_15 α hα v i hlt h3 h4 h5
      · exact g410_pair_16 α hα v i hlt h3 h4 h5
      · exact g410_pair_17 α hα v i hlt h3 h4 h5
      · exact g410_pair_18 α hα v i hlt h3 h4 h5
      · exact g410_pair_19 α hα v i hlt h3 h4 h5
      · exact absurd hlt (by simp [Fin.lt_def]; omega)

theorem g410_zdist (α : BinField 3) (hα : α ^ 3 = α + 1) : zDistance (mat410 α) 3 = 3 := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have m3 : mat410 α 3 ∈ stabSpace (mat410 α) 3 := Submodule.subset_span ⟨3, by decide, rfl⟩
  have m4 : mat410 α 4 ∈ stabSpace (mat410 α) 3 := Submodule.subset_span ⟨4, by decide, rfl⟩
  have m5 : mat410 α 5 ∈ stabSpace (mat410 α) 3 := Submodule.subset_span ⟨5, by decide, rfl⟩
  have m0 : mat410 α 0 ∈ rowSpace (mat410 α) := Submodule.subset_span ⟨0, rfl⟩
  apply le_antisymm
  · set v0 : Fin 21 → BinField 3 :=
      ![1, α ^ 2, α ^ 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with hv0
    have hS : IsOrthTo v0 (stabSpace (mat410 α) 3) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        fin_cases a
        · simp at ha
        · simp at ha
        · simp at ha
        · simp [hv0, g410_row3, dotProduct, Fin.sum_univ_succ]
        · simp [hv0, g410_row4, dotProduct, Fin.sum_univ_succ]; grind
        · simp [hv0, g410_row5, dotProduct, Fin.sum_univ_succ]; grind
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hL : ¬ IsOrthTo v0 (rowSpace (mat410 α)) := by
      intro h
      have := h _ m0
      simp [hv0, g410_row0, dotProduct, Fin.sum_univ_succ] at this
      grind
    have hw : hammingNorm v0 = 3 := by
      have : Finset.univ.filter (fun k => v0 k ≠ 0) = ({0, 1, 2} : Finset (Fin 21)) := by
        ext k; fin_cases k <;> simp [hv0, hα0]
      rw [hammingNorm, this]; rfl
    refine (iInf_le _ v0).trans ((iInf_le _ hS).trans ((iInf_le _ hL).trans ?_))
    rw [hw]; rfl
  · refine le_iInf fun v => le_iInf fun hS => le_iInf fun hL => ?_
    by_contra hlt
    have hw : hammingNorm v ≤ 2 := by
      have : (hammingNorm v : ℕ∞) < 3 := not_le.mp hlt
      have : hammingNorm v < 3 := by exact_mod_cast this
      omega
    obtain ⟨h0, h1, h2⟩ := g410_low α hα v (hS _ m3) (hS _ m4) (hS _ m5) hw
    apply hL
    intro w hw'
    induction hw' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      fin_cases a
      · exact h0
      · exact h1
      · exact h2
      · exact hS _ m3
      · exact hS _ m4
      · exact hS _ m5
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

end GongMSD

open GongMSD in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat410 α) 3 ∧ Eq41 (mat410 α) 3 ∧ zDistance (mat410 α) 3 = 3 :=
  ⟨g410_xgen α hα, g410_eq41 α hα, g410_zdist α hα⟩
