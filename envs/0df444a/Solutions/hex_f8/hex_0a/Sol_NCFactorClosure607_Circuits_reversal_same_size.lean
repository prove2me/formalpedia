-- Prove2me | solution 1 for NCFactorClosure607.Circuits.reversal_same_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:45:48.332852+00:00
-- url     : https://prove2.me/submissions/d2aba826-0069-46ae-aee1-e043de3d5619

import Mathlib
import Definitions.hex_b0.hex_b3.Def_NCFactorClosure607_Circuits_Circuit

open NCFactorClosure607.Circuits

namespace NCFactorClosure607.Circuits.BAS

variable {F : Type*} [Field F] {X : Type*}

lemma getD_map_star (l : List (FreeAlgebra F X)) (i : ℕ) :
    (l.map star).getD i 0 = star (l.getD i 0) := by
  rw [← List.getD_map (f := star) (d := (0 : FreeAlgebra F X)), star_zero]

lemma value_reverse (vals : List (FreeAlgebra F X)) (g : Gate F X) :
    (Gate.reverse g).value (vals.map star) = star (g.value vals) := by
  cases g with
  | const a => simp [Gate.reverse, Gate.value]
  | var x => simp [Gate.reverse, Gate.value]
  | add i j => simp only [Gate.reverse, Gate.value]; rw [getD_map_star, getD_map_star, star_add]
  | mul i j => simp only [Gate.reverse, Gate.value]; rw [getD_map_star, getD_map_star, star_mul]

lemma fold_reverse (gs : List (Gate F X)) (l : List (FreeAlgebra F X)) :
    (gs.map Gate.reverse).foldl (fun vals g => vals ++ [g.value vals]) (l.map star) =
      (gs.foldl (fun vals g => vals ++ [g.value vals]) l).map star := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [value_reverse, ← ih]
    simp

lemma synDegree_reverse (degs : List ℕ) (g : Gate F X) :
    (Gate.reverse g).synDegree degs = g.synDegree degs := by
  cases g <;> simp [Gate.reverse, Gate.synDegree, add_comm]

lemma operandsBelow_reverse (k : ℕ) (g : Gate F X) :
    (Gate.reverse g).OperandsBelow k ↔ g.OperandsBelow k := by
  cases g <;> simp [Gate.reverse, Gate.OperandsBelow, and_comm]

lemma getLastD_map_star (l : List (FreeAlgebra F X)) :
    (l.map star).getLastD 0 = star (l.getLastD 0) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a _ => simp [List.getLastD_eq_getLast?]

end NCFactorClosure607.Circuits.BAS

open NCFactorClosure607.Circuits.BAS in
theorem solution {F : Type*} [Field F] {X : Type*} (C : Circuit F X)
    (hC : C.WellFormed) :
    C.reverse.WellFormed ∧ C.reverse.eval = star C.eval ∧ C.reverse.size = C.size ∧
      C.reverse.synDeg = C.synDeg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa [Circuit.reverse] using hC.1, ?_⟩
    intro k g hk
    simp only [Circuit.reverse, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨g0, h0, rfl⟩ := hk
    exact (operandsBelow_reverse k g0).2 (hC.2 k g0 h0)
  · unfold Circuit.eval Circuit.gateValues Circuit.reverse
    have := fold_reverse (F := F) (X := X) C.gates []
    simp only [List.map_nil] at this
    simp only [this, getLastD_map_star]
  · simp [Circuit.reverse, Circuit.size]
  · unfold Circuit.synDeg Circuit.gateDegrees Circuit.reverse
    rw [List.foldl_map]
    simp only [synDegree_reverse]
