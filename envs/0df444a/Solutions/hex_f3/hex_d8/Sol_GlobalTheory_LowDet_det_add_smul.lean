-- Prove2me | solution 1 for GlobalTheory.LowDet.det_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:18.315406+00:00
-- url     : https://prove2.me/submissions/b945f1ca-3b87-4a4e-960e-85f0bf203f61

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
import Theorems.hex_f2.hex_49.Thm_GlobalTheory_LowDet_multilinear_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {R m n : Type} [CommRing R]
namespace GlobalTheory.LowDet
theorem _root_.solution [Fintype m] [DecidableEq m] (M V : Matrix m m R) (x : R) (hx : x * x = 0) :
    (M + x • V).det = M.det + x * ∑ i, (M.updateRow i (V i)).det := by
  exact multilinear_add_smul (Matrix.detRowAlternating : (m → R) [⋀^m]→ₗ[R] R).toMultilinearMap M V x hx
end GlobalTheory.LowDet
