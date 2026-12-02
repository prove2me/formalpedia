-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:03:51.885166+00:00
-- url     : https://prove2.me/submissions/8dcb97b1-b8f8-4c59-89b0-f2e8d630facd

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_ab.hex_c3.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution {r : R} (hr : r ≠ 0) {a : etaleColimit R K} (h : algebraMap R _ r * a = 0) : a = 0 := by
  have := flat (R := R) (K := K)
  have hreg : IsSMulRegular (etaleColimit R K) r :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  exact hreg (show r • a = r • 0 by rw [smul_zero, Algebra.smul_def, h])
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
