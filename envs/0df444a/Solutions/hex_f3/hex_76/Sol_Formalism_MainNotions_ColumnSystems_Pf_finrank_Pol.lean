-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finrank_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:49.806407+00:00
-- url     : https://prove2.me/submissions/3d0cab1b-e9eb-4602-b6de-b7957becb634

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
import Theorems.hex_84.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_tuples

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (K : Type*) [Field K] (N r : ℕ) (hr : 0 < r) (d : Fin N → ℕ) :
    Module.finrank K (Pol K r d) = ∏ i, sdXi r (d i) := by
  classical
  unfold Pol
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _), Nat.card_congr (monoEquiv N r d),
    Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_tuples r (d i) hr
end Formalism.MainNotions.ColumnSystems.Pf
