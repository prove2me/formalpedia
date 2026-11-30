-- Prove2me | Theorems.hex_45.hex_69.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_false
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_false
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:55.590795+00:00
-- url     : https://prove2.me/theorems/4569ba30-816b-44b0-8fa1-6d2a07b3b129
-- title:
--   Up Split: ff Pos false
-- statement:
--   The Up Split construction uses the ff Pos false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L81-L84

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_false (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K) (n : ℕ) :
    ffPos N p m k ψ x t ζ false n =
      ∑ d ∈ n.divisors, if ¬ p ∣ d ∧ ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0 := by sorry
