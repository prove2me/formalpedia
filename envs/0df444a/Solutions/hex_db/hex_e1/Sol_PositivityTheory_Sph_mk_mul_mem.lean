-- Prove2me | solution 1 for PositivityTheory.Sph.mk_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:15.59109+00:00
-- url     : https://prove2.me/submissions/c4e32522-fb21-4aff-98a3-d4d623f6ee71

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]
namespace PositivityTheory.Sph
theorem _root_.solution {H : Subgroup G} (x : G) {b : G} (hb : b ∈ H) : ((x * b : G) : G ⧸ H) = (x : G ⧸ H) :=
  QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact H.inv_mem hb)
end PositivityTheory.Sph
