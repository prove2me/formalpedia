-- Prove2me | Theorems.hex_32.hex_51.Thm_GlobalTheory_KummerCob_zeta_mem_range
-- name    : GlobalTheory.KummerCob.zeta_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:03:43.998243+00:00
-- url     : https://prove2.me/theorems/3251464a-17a9-514d-9953-b88b450e72ba
-- title:
--   Kummer Cob: zeta mem range
-- statement:
--   The Kummer Cob construction uses the zeta mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZetaMemRange.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZetaMemRange.lean#L8-L20

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.KummerCob

theorem GlobalTheory.KummerCob.zeta_mem_range : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Field Ω] [Algebra K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N → ζ ∈ Set.range (algebraMap K Ω) := by sorry
