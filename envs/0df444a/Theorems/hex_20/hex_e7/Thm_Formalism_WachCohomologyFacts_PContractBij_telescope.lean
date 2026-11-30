-- Prove2me | Theorems.hex_20.hex_e7.Thm_Formalism_WachCohomologyFacts_PContractBij_telescope
-- name    : Formalism.WachCohomologyFacts.PContractBij.telescope
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:41.336555+00:00
-- url     : https://prove2.me/theorems/20e7d391-b30f-5fc8-a5c9-4a90fc0e9d19
-- title:
--   PContract Bij: telescope
-- statement:
--   The PContract Bij construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L29-L35

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PContractBij
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (I : Ideal R)
variable {I}

theorem Formalism.WachCohomologyFacts.PContractBij.telescope (f : P →+ P) (y : P) (n : ℕ) :
    f (-∑ r ∈ Finset.range n, f^[r] y) - (-∑ r ∈ Finset.range n, f^[r] y) = y - f^[n] y := by sorry
