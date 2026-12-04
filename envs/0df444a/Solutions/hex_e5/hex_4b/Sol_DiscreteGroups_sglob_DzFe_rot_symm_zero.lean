-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.rot_symm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:51.728681+00:00
-- url     : https://prove2.me/submissions/0446fb74-8a6a-42a9-86bb-11bfc16c6ef1

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec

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
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution : (finRotate (m + 1)).symm 0 = Fin.last m := by
  rw [Equiv.symm_apply_eq, finRotate_last]
end DiscreteGroups.sglob.DzFe
