-- Prove2me | Theorems.hex_30.hex_a7.Thm_GlobalTheory_ImagDifferent_forall_trace_iff
-- name    : GlobalTheory.ImagDifferent.forall_trace_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:45.666281+00:00
-- url     : https://prove2.me/theorems/30a71b48-fd90-578a-9d3f-9c119f8e3076
-- title:
--   Imag Different: forall trace iff
-- statement:
--   The Imag Different construction uses the forall trace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L62-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L62-L90

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.ImagDifferent

theorem GlobalTheory.ImagDifferent.forall_trace_iff {E : Type} [Field E] [NumberField E] (t : E) :
    (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * t))) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), IsIntegral ℤ ((d : E) * t) := by sorry
