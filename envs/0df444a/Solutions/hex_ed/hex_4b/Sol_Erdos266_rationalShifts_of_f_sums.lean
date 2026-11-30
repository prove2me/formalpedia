-- Prove2me | solution 1 for Erdos266.rationalShifts_of_f_sums
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:27:41.376504+00:00
-- url     : https://prove2.me/submissions/34a2fe7f-d0d7-4f34-8753-82ecba7276a3

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_4a.hex_9e.Def_Erdos266_Glue
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
public import Theorems.hex_9c.hex_d4.Thm_Erdos266_shifted_sum_rational
public import Theorems.hex_5f.hex_dc.Thm_Erdos266_tSeq_surjective


set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
variable {a : ℕ → ℕ}
namespace Erdos266
theorem _root_.solution (ha : StrictMono a)
    (hf : ∀ i, 1 ≤ i → ∃ q : ℚ, HasSum (fun n => f i (a n)) (q : ℝ)) :
    RationalShifts a := by
  intro t _
  obtain ⟨j, hj⟩ := tSeq_surjective t
  obtain ⟨q, hq⟩ := shifted_sum_rational ha hf j
  rw [hj] at hq
  exact ⟨q, by simpa [one_div] using hq⟩
end Erdos266
