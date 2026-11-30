-- Prove2me | Theorems.hex_18.hex_e3.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_two_step
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_two_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:40:37.032064+00:00
-- url     : https://prove2.me/theorems/18e3a7ac-0801-438e-a0b3-6567d0820b64
-- title:
--   Col Asm: len two step
-- statement:
--   The Col Asm construction uses the len two step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L14-L53

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_two_step (A B P : Submodule O M) (hBA : B ≤ A) :
    Module.length O (↥A ⧸ P.comap A.subtype) =
      Module.length O (↥A ⧸ (B ⊔ P).comap A.subtype) + Module.length O (↥B ⧸ P.comap B.subtype) := by sorry
