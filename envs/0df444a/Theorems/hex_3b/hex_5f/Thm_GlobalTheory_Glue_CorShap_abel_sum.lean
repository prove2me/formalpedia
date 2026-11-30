-- Prove2me | Theorems.hex_3b.hex_5f.Thm_GlobalTheory_Glue_CorShap_abel_sum
-- name    : GlobalTheory.Glue.CorShap.abel_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:35:46.732953+00:00
-- url     : https://prove2.me/theorems/3b5f3f1e-8516-53c5-b61b-fa8e537ec3c3
-- title:
--   Cor Shap: abel sum
-- statement:
--   The Cor Shap construction uses the abel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CorestrictionCyclotomicShapiroNormalisedTrace.lean#L314-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CorestrictionCyclotomicShapiroNormalisedTrace.lean#L314-L334

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}

theorem GlobalTheory.Glue.CorShap.abel_sum [NeZero (l ^ n)] (N j : ℕ) (hj : j ≤ N) (a : Ω) (ha : a ∈ A) (f : ℕ → Ω) (hf : ∀ k, f k ∈ A) (hN : f N = f 0)
    (ta tb : ZMod (l ^ n)) :
    CgA A l n (∑ k ∈ Finset.range N, (a + (f (k + 1) - f k)) * (((if k < j then ta + tb else ta).val : ℕ) : Ω))
      ((f j - f 0) * (tb.val : Ω) + a * ((((N : ZMod (l ^ n)) * ta + j * tb).val : ℕ) : Ω)) := by sorry
