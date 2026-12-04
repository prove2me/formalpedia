-- Prove2me | solution 1 for GlobalTheory.T.unitary_compact_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:02.955145+00:00
-- url     : https://prove2.me/submissions/c41bc3b2-c439-44a8-a268-0d09e0fac8e2

import Mathlib
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_7f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimageStatement
import Theorems.hex_1e.hex_37.Thm_GlobalTheory_ThK_UnipDom_isCompact_setOf_mat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (C : Set (Matrix (Fin n) (Fin n) (AE F E))), IsCompact C → IsCompact {g : UA σ J | mat g ∈ C ∧ mat g⁻¹ ∈ C} := by
  first | exact @GlobalTheory.ThK.UnipDom.isCompact_setOf_mat_mem | exact GlobalTheory.ThK.UnipDom.isCompact_setOf_mat_mem | (intros; apply GlobalTheory.ThK.UnipDom.isCompact_setOf_mat_mem <;> assumption)
end _root_.GlobalTheory.T
