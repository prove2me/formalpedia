-- Prove2me | Theorems.hex_0c.hex_26.Thm_GlobalTheory_StrongApproximationSL2_mem_of_elementary
-- name    : GlobalTheory.StrongApproximationSL2.mem_of_elementary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:11:54.900353+00:00
-- url     : https://prove2.me/theorems/0c26a440-d0c8-5e48-8aa9-9711073b3661
-- title:
--   Strong Approximation SL2: mem of elementary
-- statement:
--   The Strong Approximation SL2 construction uses the mem of elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationSL2Adeles.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationSL2Adeles.lean#L56-L74

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_b8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveStrongApproximationAvoidingFinsetStatement
import Definitions.hex_6f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentsAdeleUnitCombinationStatement
import Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2Adeles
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
open GlobalTheory GlobalTheory.StrongApproximationSL2
variable {K R : Type} [CommRing K] [CommRing R] (φ : K →+* R) (ε : R)

theorem GlobalTheory.StrongApproximationSL2.mem_of_elementary (M : Submonoid (Matrix (Fin 2) (Fin 2) R)) (hU : ∀ x : R, !![1, x; 0, 1] ∈ M)
    (hL : ∀ x : R, !![1, 0; x, 1] ∈ M) (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1) (s u : R)
    (hu : (g 1 0 + g 1 1 * s) * u = 1) : g ∈ M := by sorry
