-- Prove2me | solution 3 for Nikodym.LowerBound.mem_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:40.14899+00:00
-- url     : https://prove2.me/submissions/fc4a9ecf-460d-4e68-9bfa-1dc9c69c546f

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
theorem solution {f : MvPolynomial (Fin d) K} : f ∈ lineIdeal b v ↔ lineRes b v f = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold lineIdeal; try unfold lineRes; first | tauto | simp_all | grind | aesop)
