-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cmono_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:45.790115+00:00
-- url     : https://prove2.me/submissions/027b82a8-4515-4e58-9d35-335a49f62900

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
theorem _root_.solution (p q : Fin n) (y : K) (h : p < q) : StrictUp (cmonoE p q y) := by
  intro a b hab
  unfold cmonoE
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd h (not_lt.2 hab)
end Formalism.MainNotions.BridgeLemma
