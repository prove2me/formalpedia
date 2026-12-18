-- Prove2me | solution 1 for P07_ControlFormulaSelectionBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:21:20.391243+00:00
-- url     : https://prove2.me/submissions/02d39d5f-6af5-40be-a651-6ffa66fe7e04

import Definitions.hex_6d.hex_10.Def_P07_ControlExpansion

namespace ControlExpansion

private theorem mux_value (v : ℕ → Bool) (t a b : F) :
    value v (mux t a b) = cond (value v t) (value v a) (value v b) := by
  cases et : value v t <;> cases ea : value v a <;> cases eb : value v b <;>
    simp [mux, value, et, ea, eb]

private theorem mux_size (t a b : F) :
    size (mux t a b) = 2 * size t + size a + size b + 6 := by
  simp [mux, size]
  omega

theorem render_value (leaf : List Bool → F) (v : ℕ → Bool) (ts : List F) (acc : List Bool) :
    value v (render leaf ts acc) = value v (leaf ((ts.map (value v)).reverse ++ acc)) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    cases e : value v t <;> simp [render, mux_value, ih, e, List.append_assoc]

theorem render_bound (leaf : List Bool → F) (ts : List F) (acc : List Bool) (A B : ℕ)
    (hleaf : ∀ w, size (leaf w) ≤ A) (htest : ∀ t ∈ ts, size t ≤ B) :
    size (render leaf ts acc) + (2 * B + 6) ≤ 2 ^ ts.length * (A + (2 * B + 6)) := by
  induction ts generalizing acc with
  | nil => simpa [render] using Nat.add_le_add_right (hleaf acc) (2 * B + 6)
  | cons t ts ih =>
    have lim := htest t (List.mem_cons_self ..)
    have rest : ∀ t ∈ ts, size t ≤ B := fun u hu => htest u (List.mem_cons_of_mem _ hu)
    have l := ih (true :: acc) rest
    have r := ih (false :: acc) rest
    simp only [render, mux_size, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ ts.length) 2]
    omega

end ControlExpansion

theorem solution :
    (∀ (leaf : List Bool → ControlExpansion.F) (v : ℕ → Bool)
       (ts : List ControlExpansion.F) (acc : List Bool),
       ControlExpansion.value v (ControlExpansion.render leaf ts acc) =
         ControlExpansion.value v (leaf ((ts.map (ControlExpansion.value v)).reverse ++ acc))) ∧
    (∀ (leaf : List Bool → ControlExpansion.F) (ts : List ControlExpansion.F)
       (acc : List Bool) (A B : ℕ),
       (∀ w, ControlExpansion.size (leaf w) ≤ A) →
       (∀ t ∈ ts, ControlExpansion.size t ≤ B) →
       ControlExpansion.size (ControlExpansion.render leaf ts acc) + (2 * B + 6) ≤
         2 ^ ts.length * (A + (2 * B + 6))) := by
  constructor
  · exact ControlExpansion.render_value
  · exact ControlExpansion.render_bound

#print axioms solution
