-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:21:32.489501+00:00
-- url     : https://prove2.me/submissions/6af67feb-ce33-4f1c-9b75-d94f931e2dcd

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


attribute [local simp] SquareMaximality.ClosedWalk.signValue_not

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (γ : OneWord n) (i : Fin n)
    (hi : i.1 < σ) : reflectAt σ γ i = γ i := by
  simp [reflectAt, hi]
end SquareMaximality.ClosedWalk
