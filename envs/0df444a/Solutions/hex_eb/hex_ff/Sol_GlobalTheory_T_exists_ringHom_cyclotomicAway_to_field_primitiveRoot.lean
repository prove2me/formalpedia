-- Prove2me | solution 1 for GlobalTheory.T.exists_ringHom_cyclotomicAway_to_field_primitiveRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:36.303865+00:00
-- url     : https://prove2.me/submissions/63085125-4aa9-4f0e-8308-35030adda480

import Mathlib
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomCyclotomicAwayToFieldPrimitiveRoot
import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLift
import Definitions.hex_92.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomCyclotomicAwayToFieldPrimitiveRootStatement
import Theorems.hex_2a.hex_9f.Thm_GlobalTheory_CycLift_exists_hom_to_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SiegelTor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : ℕ), M ≠ 0 → ∀ (K : Type) [Field K] (y : K), IsPrimitiveRoot y M → IsUnit (M : K) →
  ∃ β : cycAway M →+* K, β (zetaAway M) = y := by
  first | (exact @GlobalTheory.CycLift.exists_hom_to_field) | (exact GlobalTheory.CycLift.exists_hom_to_field) | (intros; apply GlobalTheory.CycLift.exists_hom_to_field  <;> assumption)
end _root_.GlobalTheory.T
