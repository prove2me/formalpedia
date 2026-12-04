-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BlockPermutation.ptMat_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:10.029145+00:00
-- url     : https://prove2.me/submissions/23e95136-2675-4cc4-852c-e20a4afc411b

import Mathlib
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d6.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
import Theorems.hex_f5.hex_63.Thm_Formalism_L2_SG_Pf_BlockPermutation_ptMat_mul_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj Matrix
variable {K : Type*} [Field K] {N : ℕ} (p : Point K N)
namespace Formalism.L2.SG.Pf.BlockPermutation
theorem _root_.solution : IsUnit (ptMat p).det := Matrix.isUnit_det_of_right_inverse (ptMat_mul_mono p)
end Formalism.L2.SG.Pf.BlockPermutation
