-- Prove2me | solution 1 for PPSLattice.appendCircuitTotal_eval_and_size
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:20:37.949275+00:00
-- url     : https://prove2.me/submissions/71f899fe-2c05-4cd7-a037-83ac5e42b178

import Definitions.hex_9e.hex_66.Def_PPSLattice_AppendCircuitTotal
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

private theorem appendCircuitTotal_eval (ell : ℕ) (C D : RestrictedDec.Circuit) (input : Str)
    (h : input.length = ell) :
    (appendCircuitTotal ell C D).eval input = C.eval input ++ D.eval input := by
  let C₀ : RestrictedDec.Circuit := { C with outs := [] }
  have second := appendCircuit_eval ell C₀ D input h (by simp [C₀])
  change ((shiftCircuit ell C.gates.length D).outs.map fun o =>
    (wires (appendCircuit ell C D) input).getD o false) = D.eval input at second
  have first : (C.outs.map fun o => (wires (appendCircuit ell C D) input).getD
      (if o < ell + C.gates.length then o else ell + (appendCircuit ell C D).gates.length)
      false) = C.eval input := by
    unfold RestrictedDec.Circuit.eval
    change _ = C.outs.map (fun o => (wires C input).getD o false)
    apply List.map_congr_left
    intro o _
    have hlen : (wires C input).length = ell + C.gates.length := by rw [length_wires, h]
    by_cases ho : o < ell + C.gates.length
    · rw [if_pos ho, wires_appendCircuit ell C D input h]
      exact List.getD_append _ _ _ _ (hlen ▸ ho)
    · rw [if_neg ho]
      rw [List.getD_eq_default _ _ (by rw [length_wires, h]),
        List.getD_eq_default _ _ (hlen ▸ Nat.le_of_not_gt ho)]
  unfold RestrictedDec.Circuit.eval
  change ((appendCircuitTotal ell C D).outs.map fun o =>
    (wires (appendCircuit ell C D) input).getD o false) = C.eval input ++ D.eval input
  simpa only [appendCircuitTotal, List.map_append, List.map_map, Function.comp_def] using
    congrArg₂ (· ++ ·) first second

end PPSLattice

open PPSLattice

theorem solution (ell : ℕ) (C D : RestrictedDec.Circuit) (input : Str) (h : input.length = ell) :
    (appendCircuitTotal ell C D).eval input = C.eval input ++ D.eval input ∧
    circSize (appendCircuitTotal ell C D) = circSize C + circSize D :=
  ⟨appendCircuitTotal_eval ell C D input h, circSize_appendCircuit ell C D⟩
