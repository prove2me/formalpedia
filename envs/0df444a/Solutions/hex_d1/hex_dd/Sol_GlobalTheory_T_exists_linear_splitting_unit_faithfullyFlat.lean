-- Prove2me | solution 1 for GlobalTheory.T.exists_linear_splitting_unit_faithfullyFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:00.633449+00:00
-- url     : https://prove2.me/submissions/e163bf8b-5411-4b11-81b5-8787a97f2199

import Mathlib
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSplittingUnitFaithfullyFlat
import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSplittingUnitFaithfullyFlatStatement
import Theorems.hex_f0.hex_00.Thm_GlobalTheory_unit_splits_of_projective_faithfullyFlat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R D : Type) [CommRing R] [CommRing D] [Algebra R D], Module.Finite R D →
    Module.Projective R D → Module.FaithfullyFlat R D → ∃ τ : D →ₗ[R] R, τ 1 = 1 := by
  first | (exact @GlobalTheory.unit_splits_of_projective_faithfullyFlat) | (exact GlobalTheory.unit_splits_of_projective_faithfullyFlat) | (intros; apply GlobalTheory.unit_splits_of_projective_faithfullyFlat  <;> assumption)
end _root_.GlobalTheory.T
