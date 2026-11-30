-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.colU_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:30:53.597242+00:00
-- url     : https://prove2.me/submissions/c8ce89ce-b543-4902-9991-87660bff4477

import Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
import Definitions.hex_4f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LongElementConjUnipotentRadical
import Definitions.hex_a9.hex_c0.Def_Development_DiscreteGroups_GlobalIrreducibility_ColUSingleOfGe
import Theorems.hex_37.hex_6f.Thm_DiscreteGroups_sglob_LConvGenM_colM_add
import Theorems.hex_6a.hex_fd.Thm_DiscreteGroups_sglob_LConvGenM_val_colU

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
theorem _root_.solution (j : ℕ) (c d : Fin n → k) : colU j (c + d) = colU j c * colU j d := by
  ext : 1
  rw [Units.val_mul, val_colU, val_colU, val_colU, colM_add, add_mul, one_mul, mul_add, mul_one, colM_mul]
  abel
end DiscreteGroups.sglob.LConvGenM
