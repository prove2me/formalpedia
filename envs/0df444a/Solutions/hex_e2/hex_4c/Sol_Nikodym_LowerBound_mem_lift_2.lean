-- Prove2me | solution 2 for Nikodym.LowerBound.mem_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:30.547125+00:00
-- url     : https://prove2.me/submissions/d16ab248-a284-42ab-92aa-99ec736d74eb

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {S : Set (Fin d → ℕ)} {β : Fin (d + 1) → ℕ} : β ∈ lift S ↔ Fin.init β ∈ S :=
  Iff.rfl
end Nikodym.LowerBound
