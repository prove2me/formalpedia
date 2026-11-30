-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.exists_unique_anchor_on_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:54.078126+00:00
-- url     : https://prove2.me/submissions/5bdc39fd-1630-45c4-9591-9267844f97d5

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
theorem _root_.solution (e : E) : ∃! f, ∃ t : F, P.b f = P.b e + t • P.v e :=
  ⟨e, ⟨0, by rw [zero_smul, add_zero]⟩, fun _ hf ↦ P.eq_of_mem_line hf⟩
end Nikodym.LowerBound.PrivateFamily
