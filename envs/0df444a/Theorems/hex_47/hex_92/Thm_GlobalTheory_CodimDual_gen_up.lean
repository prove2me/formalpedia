-- Prove2me | Theorems.hex_47.hex_92.Thm_GlobalTheory_CodimDual_gen_up
-- name    : GlobalTheory.CodimDual.gen_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:24.262661+00:00
-- url     : https://prove2.me/theorems/479296e8-99fa-5dcf-accd-18a27ebddb64
-- title:
--   Codim Dual: gen up
-- statement:
--   The Codim Dual construction uses the gen up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L147-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L147-L158

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] (M : Submonoid B) [IsLocalization M B']
include M

theorem GlobalTheory.CodimDual.gen_up (Q' : Ideal B') [hQ : Q'.IsPrime] (s : B)
    (hs : ∀ y ∈ Q'.under B, ∃ c r : B, r ∉ Q'.under B ∧ r * y = c * s) :
    ∀ y ∈ Q', ∃ c r : B', r ∉ Q' ∧ r * y = c * algebraMap B B' s := by sorry
