-- Prove2me | Theorems.hex_0f.hex_9e.Thm_GlobalTheory_MinkowskiExact_card_two_group_dvd
-- name    : GlobalTheory.MinkowskiExact.card_two_group_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:54.835808+00:00
-- url     : https://prove2.me/theorems/0f9e49a1-f1b6-4a63-be72-8b96ad1edbad
-- title:
--   Minkowski Exact: card two group dvd
-- statement:
--   The Minkowski Exact construction uses the card two group dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L150-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L150-L187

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

theorem GlobalTheory.MinkowskiExact.card_two_group_dvd {H : Type} [Group H] [Fintype H] {n k : ℕ} (ρ : H →* Matrix (Fin n) (Fin n) ℤ)
    (hρ : ∀ g, ρ g = 1 → g = 1) (hk : Fintype.card H = 2 ^ k) : 2 ^ k ∣ 2 ^ n * n.factorial := by sorry
