-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.posAdd_cdist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:00:16.953055+00:00
-- url     : https://prove2.me/submissions/e6a2c238-663a-4254-9f98-97900950b988

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (x y : Fin n') : posAdd x (cdist x y) = y := by
  apply Fin.ext
  show (x.val + cdist x y) % n' = y.val
  rcases cd_cases x y with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  · rw [e, show x.val + (y.val + n' - x.val) = y.val + n' by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt y.isLt]
end Formalism.MainNotions.ColumnSystems.Pf
