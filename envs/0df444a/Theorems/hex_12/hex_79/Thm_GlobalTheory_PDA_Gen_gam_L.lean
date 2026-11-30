-- Prove2me | Theorems.hex_12.hex_79.Thm_GlobalTheory_PDA_Gen_gam_L
-- name    : GlobalTheory.PDA.Gen.gam_L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:18.600213+00:00
-- url     : https://prove2.me/theorems/12795252-44e9-513b-8d93-69d1e7fb0082
-- title:
--   Gen: gam L
-- statement:
--   The Gen construction uses the gam L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L197-L202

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
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}

theorem GlobalTheory.PDA.Gen.gam_L (h0 : ∀ i, g i 0 = 1) (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n))
    (hE : ∀ c : ι →₀ B, L x c = 0 → E g c = 1) (n : ℕ) (c : ι →₀ B) :
    gam x g n (L x c) = coeff n (E g c) := by sorry
