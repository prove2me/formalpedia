-- Prove2me | solution 1 for GlobalTheory.InvIdem.continuous_sglI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:50:56.886832+00:00
-- url     : https://prove2.me/submissions/012940cf-dc9e-4bbb-97db-06eaf7d740b3

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.InvIdem
variable {F : Type} [Field F] [NumberField F]
open Classical
namespace GlobalTheory.InvIdem
theorem _root_.solution (w : InfinitePlace F) : Continuous (sglI (F := F) w) := by
  unfold sglI
  exact (continuous_single w).prodMk continuous_const
end GlobalTheory.InvIdem
