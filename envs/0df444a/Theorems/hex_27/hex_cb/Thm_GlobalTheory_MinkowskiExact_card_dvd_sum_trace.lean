-- Prove2me | Theorems.hex_27.hex_cb.Thm_GlobalTheory_MinkowskiExact_card_dvd_sum_trace
-- name    : GlobalTheory.MinkowskiExact.card_dvd_sum_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:24.241668+00:00
-- url     : https://prove2.me/theorems/27cb78d7-3f79-4d4e-b891-2ffe466682cf
-- title:
--   Minkowski Exact: card dvd sum trace
-- statement:
--   The Minkowski Exact construction uses the card dvd sum trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L9-L38

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial

theorem GlobalTheory.MinkowskiExact.card_dvd_sum_trace {H ι : Type} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) : (Fintype.card H : ℤ) ∣ ∑ g, (ρ g).trace := by sorry
