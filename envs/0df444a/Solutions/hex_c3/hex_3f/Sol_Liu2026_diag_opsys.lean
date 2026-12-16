-- Prove2me | solution 1 for Liu2026.diag_opsys
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:33:42.167551+00:00
-- url     : https://prove2.me/submissions/2b3d53aa-ac9b-490e-b9a6-5152327924cf

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem diag_opsys_arch (n : ℕ) : IsOpSys (diagAlg n) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact Matrix.one_apply_ne hab
  · intro X hX a b hab
    simp [Matrix.conjTranspose_apply, hX b a (Ne.symm hab)]

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) : IsOpSys (diagAlg n) := by
  apply Liu2026.diag_opsys_arch <;> assumption
