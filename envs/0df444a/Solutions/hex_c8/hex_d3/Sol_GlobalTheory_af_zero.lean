-- Prove2me | solution 1 for GlobalTheory.af_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:37.465139+00:00
-- url     : https://prove2.me/submissions/ec499344-850a-4ada-a710-9291cb8eefe5

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_58.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
noncomputable section
open GlobalTheory
open Classical
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
namespace GlobalTheory
theorem _root_.solution (y : Af F) (h : ∀ v, evalV F v y = 0) : y = 0 := by
  ext v
  exact congrArg _ (h v)
end GlobalTheory
