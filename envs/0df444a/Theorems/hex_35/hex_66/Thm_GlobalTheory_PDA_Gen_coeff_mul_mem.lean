-- Prove2me | Theorems.hex_35.hex_66.Thm_GlobalTheory_PDA_Gen_coeff_mul_mem
-- name    : GlobalTheory.PDA.Gen.coeff_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:23.083143+00:00
-- url     : https://prove2.me/theorems/356630f1-a0f9-5b71-8bc0-0f490ce579cc
-- title:
--   Gen: coeff mul mem
-- statement:
--   The Gen construction uses the coeff mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L114-L121

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]

theorem GlobalTheory.PDA.Gen.coeff_mul_mem {J : Ideal B} {p q : PowerSeries B} (hp : ∀ n, n ≠ 0 → coeff n p ∈ J)
    (hq : ∀ n, n ≠ 0 → coeff n q ∈ J) (n : ℕ) (hn : n ≠ 0) : coeff n (p * q) ∈ J := by sorry
