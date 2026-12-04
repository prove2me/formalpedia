-- Prove2me | solution 1 for GlobalTheory.WhitBump.continuous_sdM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:58.950478+00:00
-- url     : https://prove2.me/submissions/bceb2dec-4d28-45bf-8c57-05fa607328da

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable {E} {n : ℕ}
namespace GlobalTheory.WhitBump
theorem _root_.solution : Continuous fun x : Lie E n => sdM (Matrix.of x) := by
  unfold sdM
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_apply j).comp (continuous_apply i)
end GlobalTheory.WhitBump
