-- Prove2me | solution 1 for Erdos266.rational_shifts_of_construction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:34:48.078126+00:00
-- url     : https://prove2.me/submissions/d906423c-7426-4afc-b2c9-5f6b7e3743a7

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_4a.hex_9e.Def_Erdos266_Glue
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
public import Theorems.hex_ed.hex_4b.Thm_Erdos266_rationalShifts_of_f_sums

set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
variable {a : ℕ → ℕ}
namespace Erdos266
theorem _root_.solution
    (h : ∃ a : ℕ → ℕ, StrictMono a ∧ 1 ≤ a 0 ∧
      ∀ i, 1 ≤ i → ∃ q : ℚ, HasSum (fun n => f i (a n)) (q : ℝ)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 ≥ 1 ∧
      (∀ t : ℚ, (¬ ∃ n : ℕ, t = -(a n)) →
        (∃ q : ℚ, HasSum (fun n : ℕ => ((1 : ℝ) / ((a n) + t))) q)) := by
  obtain ⟨a, ha, h0, hf⟩ := h
  exact ⟨a, ha, h0, rationalShifts_of_f_sums ha hf⟩
end Erdos266
