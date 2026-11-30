-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dL_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:14.995862+00:00
-- url     : https://prove2.me/submissions/0e549c1a-d904-4eb5-8295-e019dbf261fb

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_9f.hex_14.Thm_Formalism_MainNotions_flipOneThree_Pf_normalized_group_order_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : 0 ≤ dL R lam0 := by
  unfold dL
  exact div_nonneg (Nat.cast_nonneg _) (normalized_group_order_nonneg R _)
end Formalism.MainNotions.flipOneThree.Pf
