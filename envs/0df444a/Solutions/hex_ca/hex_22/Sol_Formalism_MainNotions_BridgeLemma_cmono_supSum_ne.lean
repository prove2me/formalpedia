-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cmono_supSum_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:46.843857+00:00
-- url     : https://prove2.me/submissions/8e7beebf-f5cb-4132-829e-1663f960bfa0

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_79.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p q : Fin n) (y : K) (h : q.val ≠ p.val + 1) : supSum (cmonoE p q y) = 0 := by
  unfold supSum
  refine Finset.sum_eq_zero (fun a _ => ?_)
  split_ifs with h1
  · unfold cmonoE
    rw [if_neg]
    rintro ⟨rfl, h2⟩
    exact h (by rw [← h2])
  · rfl
end Formalism.MainNotions.BridgeLemma
