-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.residue_eq_zero_iff_toK_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:15.154714+00:00
-- url     : https://prove2.me/submissions/63dce40a-bd5c-4c7e-896b-6440ebc624f4

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Theorems.hex_1a.hex_0d.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_maximalIdeal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution (y : etaleColimit R K) : residue _ y = 0 ↔ toK y = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq, RingHom.mem_ker]
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
