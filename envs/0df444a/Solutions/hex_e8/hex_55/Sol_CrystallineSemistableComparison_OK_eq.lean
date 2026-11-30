-- Prove2me | solution 1 for CrystallineSemistableComparison.OK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:50.139612+00:00
-- url     : https://prove2.me/submissions/1afabf32-dfb9-4beb-a541-ba17ac2b9a9f

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Theorems.hex_db.hex_d5.Thm_CrystallineSemistableComparison_isIntegral_iff_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution : OK l K = (integralClosure ℤ_[l] K).toSubring := by
  ext x
  rw [mem_OK, ← isIntegral_iff_norm_le]
  show _ ↔ IsIntegral ℤ_[l] x
  exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ_[l]) Subtype.val_injective)
end CrystallineSemistableComparison
