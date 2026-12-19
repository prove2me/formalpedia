-- Prove2me | solution 1 for GlobalTheory.SmallMat.norm_natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:31:07.528324+00:00
-- url     : https://prove2.me/submissions/ce3f76c3-639d-410b-a23e-bd7e64d8716b

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
open GlobalTheory GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.SmallMat
theorem _root_.solution (b : ℕ) : ‖(b : Qbar l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ b
end GlobalTheory.SmallMat
