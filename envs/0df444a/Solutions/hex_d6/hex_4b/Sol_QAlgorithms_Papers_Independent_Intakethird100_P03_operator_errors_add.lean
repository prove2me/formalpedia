-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.operator_errors_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:14:21.930706+00:00
-- url     : https://prove2.me/submissions/d5836610-45af-488f-b94f-5c42dd8f2a4e

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator

open QAlgorithms

private theorem orderedProd_mem_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (U : Fin L → Matrix I I ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ) :
    orderedProd U ∈ Matrix.unitaryGroup I ℂ := by
  apply (Matrix.unitaryGroup I ℂ).list_prod_mem
  intro A hA
  rw [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨j, rfl⟩ := hA
  exact hU j

private theorem orderedProd_succ {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (U : Fin (L + 1) → Matrix I I ℂ) :
    orderedProd U = orderedProd (fun j : Fin L => U j.succ) * U 0 := by
  simp only [orderedProd, List.ofFn_succ, List.reverse_cons, List.prod_append,
    List.prod_singleton]

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (L : ℕ) (U V : Fin L → Matrix I I ℂ) (delta : Fin L → ℝ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup I ℂ)
    (hd : ∀ j, 0 ≤ delta j) (happrox : ∀ j, specNorm (V j - U j) ≤ delta j) :
    specNorm (orderedProd V - orderedProd U) ≤ ∑ j, delta j := by
  change ∀ j, ‖V j - U j‖ ≤ delta j at happrox
  change ‖orderedProd V - orderedProd U‖ ≤ ∑ j, delta j
  induction L with
  | zero => simp [orderedProd]
  | succ L ih =>
    let U' (j : Fin L) := U j.succ
    let V' (j : Fin L) := V j.succ
    let d' (j : Fin L) := delta j.succ
    have hInd := ih U' V' d' (fun j => hU j.succ) (fun j => hV j.succ)
      (fun j => hd j.succ) (fun j => happrox j.succ)
    have hUprod := orderedProd_mem_unitary U' (fun j => hU j.succ)
    rw [orderedProd_succ, orderedProd_succ]
    change ‖orderedProd V' * V 0 - orderedProd U' * U 0‖ ≤ ∑ j, delta j
    calc
      _ = ‖(orderedProd V' - orderedProd U') * V 0 + orderedProd U' * (V 0 - U 0)‖ := by
        congr 1
        rw [Matrix.sub_mul, Matrix.mul_sub]
        abel
      _ ≤ ‖(orderedProd V' - orderedProd U') * V 0‖ + ‖orderedProd U' * (V 0 - U 0)‖ :=
        norm_add_le _ _
      _ = ‖orderedProd V' - orderedProd U'‖ + ‖V 0 - U 0‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ (hV 0),
          CStarRing.norm_mem_unitary_mul _ hUprod]
      _ ≤ (∑ j, d' j) + delta 0 := add_le_add hInd (happrox 0)
      _ = ∑ j, delta j := by
        rw [Fin.sum_univ_succ]
        exact add_comm _ _
