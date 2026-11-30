-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.filter_on_line_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:05.592127+00:00
-- url     : https://prove2.me/submissions/a803dc8b-0c99-4c43-9b9d-5c2bf352a316

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_65.hex_ae.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_mem_line

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E) [DecidablePred fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e] :
    (univ.filter fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e) = {e} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨mem_univ e, 0, by rw [zero_smul, add_zero]⟩, fun f hf ↦ ?_⟩
  exact P.eq_of_mem_line (mem_filter.mp hf).2
end Nikodym.LowerBound.PrivateFamily
