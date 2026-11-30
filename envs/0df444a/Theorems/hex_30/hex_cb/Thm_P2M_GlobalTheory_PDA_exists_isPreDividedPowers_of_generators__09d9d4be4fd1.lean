-- Prove2me | Theorems.hex_30.hex_cb.Thm_P2M_GlobalTheory_PDA_exists_isPreDividedPowers_of_generators__09d9d4be4fd1
-- name    : P2M_GlobalTheory_PDA_exists_isPreDividedPowers_of_generators__09d9d4be4fd1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:57.947661+00:00
-- url     : https://prove2.me/theorems/30cba7c8-12c8-50df-9d0c-715d62001052
-- title:
--   P2 M Global Theory PDA exists is Pre Divided Powers of generators  09d9d4be4fd1: P2 M Global Theory PDA exists is Pre Divided Powers of generators  09d9d4be4fd1
-- statement:
--   The P2 M Global Theory PDA exists is Pre Divided Powers of generators  09d9d4be4fd1 construction uses the P2 M Global Theory PDA exists is Pre Divided Powers of generators  09d9d4be4fd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L212-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L212-L248

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open GlobalTheory GlobalTheory.PDA
open Gen

theorem P2M_GlobalTheory_PDA_exists_isPreDividedPowers_of_generators__09d9d4be4fd1 : ∀ (B ι : Type) [CommRing B] (x : ι → B) (g : ι → ℕ → B), (∀ i, g i 0 = 1) →
    (∀ i, g i 1 = x i) → (∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x)) →
    (∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) →
    (∀ c : ι →₀ B, (c.sum fun i a ↦ a * x i) = 0 → (c.prod fun i a ↦ PowerSeries.mk fun n ↦ a ^ n * g i n) = 1) →
    ∃ γ : ℕ → B → B, IsPreDP (Ideal.span (Set.range x)) γ ∧ ∀ i n, γ n (x i) = g i n := by sorry

alias «GlobalTheory».«PDA».«exists_isPreDividedPowers_of_generators₂» := P2M_GlobalTheory_PDA_exists_isPreDividedPowers_of_generators__09d9d4be4fd1
