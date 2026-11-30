-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvKir.Kinv_mul_Kmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:09:01.927725+00:00
-- url     : https://prove2.me/submissions/d56f656c-fcf2-4ebd-bb16-195744b2012b

import Mathlib
import Definitions.hex_6c.hex_9f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirB
import Definitions.hex_ab.hex_c6.Def_Development_DiscreteGroups_GlobalIrreducibility_KmatMulKinv
import Theorems.hex_e6.hex_b8.Thm_DiscreteGroups_sglob_LConvKir_Kmat_mul_Kinv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}
namespace DiscreteGroups.sglob.LConvKir
theorem _root_.solution (jj : Fin (m + 1)) (a : Fin (m + 1) → k) (ha : a jj ≠ 0) :
    Kinv jj a * Kmat jj a = 1 :=
  mul_eq_one_comm.1 (Kmat_mul_Kinv jj a ha)
end DiscreteGroups.sglob.LConvKir
