-- Prove2me | solution 1 for CrystallineSemistableComparison.witt_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:08:37.101911+00:00
-- url     : https://prove2.me/submissions/3347ec30-8c61-4708-b6be-7c80c7f897c7

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable (l : ℕ) [hl : Fact l.Prime] (k : Type) [Field k] [CharP k l]
namespace CrystallineSemistableComparison
theorem _root_.solution (u : ℕ) (h : ¬ l ∣ u) : IsUnit (u : WittVector l k) :=
  WittVector.isUnit_of_coeff_zero_ne_zero _ (by
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact fun e => h ((CharP.cast_eq_zero_iff k l u).1 e))
end CrystallineSemistableComparison
