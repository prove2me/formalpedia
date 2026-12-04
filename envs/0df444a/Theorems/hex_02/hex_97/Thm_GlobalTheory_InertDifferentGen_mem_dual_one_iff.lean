-- Prove2me | Theorems.hex_02.hex_97.Thm_GlobalTheory_InertDifferentGen_mem_dual_one_iff
-- name    : GlobalTheory.InertDifferentGen.mem_dual_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:54:24.43002+00:00
-- url     : https://prove2.me/theorems/02977526-f8d5-5a58-9b6b-74fdc1c1da9f
-- title:
--   Inert Different Gen: mem dual one iff
-- statement:
--   The Inert Different Gen construction uses the mem dual one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L29-L44

import Mathlib
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_15.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseFieldGeneratorLocalDifferentInertPlace
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.InertDifferentGen

theorem GlobalTheory.InertDifferentGen.mem_dual_one_iff {E : Type} [Field E] [NumberField E] (e : E) :
    e ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔
      ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e)) := by sorry
