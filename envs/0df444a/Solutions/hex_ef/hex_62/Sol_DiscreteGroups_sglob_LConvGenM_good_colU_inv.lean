-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.good_colU_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:27.193287+00:00
-- url     : https://prove2.me/submissions/0cddd001-8314-4fde-adb7-a8eec1b2943c

import Definitions.hex_c3.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_MulRowOfGood
import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
import Theorems.hex_3c.hex_6f.Thm_DiscreteGroups_sglob_LConvGenM_good_colU
import Theorems.hex_41.hex_50.Thm_DiscreteGroups_sglob_LConvGenM_colU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
namespace DiscreteGroups.sglob.LConvGenM
theorem _root_.solution (j : ℕ) (c : Fin n → k) :
    Good j (((colU j c)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  rw [colU_inv]; exact good_colU j _
end DiscreteGroups.sglob.LConvGenM
