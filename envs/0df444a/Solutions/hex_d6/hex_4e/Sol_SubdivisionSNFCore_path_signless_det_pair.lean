-- Prove2me | solution 1 for SubdivisionSNFCore.path_signless_det_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:13:34.030517+00:00
-- url     : https://prove2.me/submissions/d77bb237-50af-4b92-95d4-863bbafcd29a

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (m : Nat) :
    pathSignlessDet m = (m : Int) + 1 ∧ pathSignlessDet (m + 1) = (m : Int) + 2 := by
  induction m with
  | zero => constructor <;> rfl
  | succ m ih =>
    rcases ih with ⟨ih0, ih1⟩
    constructor
    · exact ih1
    · change 2 * pathSignlessDet (m + 1) - pathSignlessDet m = (m + 1 : Int) + 2
      rw [ih1, ih0]
      omega
