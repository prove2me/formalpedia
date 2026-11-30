-- Prove2me | Theorems.hex_41.hex_8e.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_inv_lemma
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.inv_lemma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:06.194793+00:00
-- url     : https://prove2.me/theorems/418e40bf-55c1-4c5f-900a-9fb3757bd510
-- title:
--   Concrete Dictionary Lemmas: inv lemma
-- statement:
--   The Concrete Dictionary Lemmas construction uses the inv lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L137-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L137-L168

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

theorem Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.inv_lemma (s : ℕ) (ω : ℤ_[l]) (hω : IsPrimitiveRoot ω s) (T : PowerSeries ℤ_[l])
    (hT : subst (brk l ω) T = T) : X ^ s ∣ T - C (constantCoeff T) := by sorry
