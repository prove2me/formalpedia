-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.isMirabolic_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:30.059937+00:00
-- url     : https://prove2.me/submissions/40ce741e-ce48-4d14-9e4c-5d3aba617c03

import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
import Definitions.hex_a6.hex_7c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigB
import Theorems.hex_0a.hex_e1.Thm_DiscreteGroups_sglob_LConv_mul_apply_last_of_isMirabolic
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {a b : GL (Fin (m + 1)) k} (ha : IsP a) (hb : IsP b) : IsP (a * b) := fun j =>
  (mul_apply_last_of_isMirabolic ha j).trans (hb j)
end DiscreteGroups.sglob.LConv
