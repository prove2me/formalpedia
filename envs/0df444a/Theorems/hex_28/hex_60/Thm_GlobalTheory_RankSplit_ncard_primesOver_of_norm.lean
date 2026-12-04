-- Prove2me | Theorems.hex_28.hex_60.Thm_GlobalTheory_RankSplit_ncard_primesOver_of_norm
-- name    : GlobalTheory.RankSplit.ncard_primesOver_of_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:26.718113+00:00
-- url     : https://prove2.me/theorems/28606587-7737-5ad7-9c99-cc88a47a7e99
-- title:
--   Rank Split: ncard primes Over of norm
-- statement:
--   The Rank Split construction uses the ncard primes Over of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardPrimesOverOfNorm.lean#L18-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardPrimesOverOfNorm.lean#L18-L50

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_76.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardPrimesOverOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RankSplit
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain

theorem GlobalTheory.RankSplit.ncard_primesOver_of_norm {E : Type} [Field E] [NumberField E] {p : ℕ} (hp : p.Prime)
    (h : ∀ P : Ideal (𝓞 E), P.IsMaximal → ((p : 𝓞 E) ∈ P) → Ideal.absNorm P = p ∧ (p : 𝓞 E) ∉ P ^ 2) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 E)).ncard = Module.finrank ℚ E := by sorry
