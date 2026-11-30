-- Prove2me | Theorems.hex_0a.hex_81.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_const_subst
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.const_subst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:55.754176+00:00
-- url     : https://prove2.me/theorems/0a8104d4-2315-4bb6-9485-edb98e27e053
-- title:
--   Concrete Dictionary Lemmas: const subst
-- statement:
--   The Concrete Dictionary Lemmas construction uses the const subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L73-L82

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.const_subst (h f : PowerSeries ℤ_[l]) (hh : constantCoeff h = 0) :
    constantCoeff (subst h f) = constantCoeff f := by sorry
