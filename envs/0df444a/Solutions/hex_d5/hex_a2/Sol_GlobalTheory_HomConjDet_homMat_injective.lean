-- Prove2me | solution 1 for GlobalTheory.HomConjDet.homMat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:41:19.98813+00:00
-- url     : https://prove2.me/submissions/9a9efb62-37e8-47a5-ae04-b02b2426c0ae

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspace
import Theorems.hex_35.hex_04.Thm_GlobalTheory_HomConjDet_homMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.HomConjDet
variable {n : ℕ}
namespace GlobalTheory.HomConjDet
theorem _root_.solution (P Q : Submodule ℂ (Fin n → ℂ)) : Function.Injective (homMat P Q) := by
  intro S T h
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := P.mkQ_surjective x
  apply Subtype.ext
  rw [← homMat_mulVec, ← homMat_mulVec, h]
end GlobalTheory.HomConjDet
