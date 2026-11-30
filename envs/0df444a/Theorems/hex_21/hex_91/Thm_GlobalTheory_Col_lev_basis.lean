-- Prove2me | Theorems.hex_21.hex_91.Thm_GlobalTheory_Col_lev_basis
-- name    : GlobalTheory.Col.lev_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:47.109846+00:00
-- url     : https://prove2.me/theorems/2191e1b4-d762-4f79-91bc-20c7fa2277b5
-- title:
--   Col: lev basis
-- statement:
--   The Col construction uses the lev basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsColemanLevelRingBasisOneAddXPow.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsColemanLevelRingBasisOneAddXPow.lean#L72-L83

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColemanLevelRingBasisOneAddXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.lev_basis : ∀ (R : Type) [CommRing R] (p m : ℕ) [hp : Fact p.Prime], IsAdicComplete (Ideal.span {(p : R)}) R →
    ∃ b : Module.Basis (Fin (Nat.totient (p ^ m))) R (lev R p m), ∀ i, b i = ev R p m ((1 + X) ^ (i : ℕ)) := by sorry
