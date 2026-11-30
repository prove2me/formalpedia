-- Prove2me | Theorems.hex_0c.hex_88.Thm_P2M_FubiniStudyChowHeightFormula__Adr_pre_of_gens_736abc4c6c6d
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_pre_of_gens_736abc4c6c6d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:05.738398+00:00
-- url     : https://prove2.me/theorems/0c8831bc-5586-5c51-9c18-53e785933950
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr pre of gens 736abc4c6c6d: P2 M Fubini Study Chow Height Formula  Adr pre of gens 736abc4c6c6d
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr pre of gens 736abc4c6c6d construction uses the P2 M Fubini Study Chow Height Formula  Adr pre of gens 736abc4c6c6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L75-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L75-L151

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries Finset
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_pre_of_gens_736abc4c6c6d (B ι : Type) [CommRing B] (x : ι → B) (g : ι → ℕ → B) (h0 : ∀ i, g i 0 = 1)
    (h1 : ∀ i, g i 1 = x i) (hm : ∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x))
    (hmul : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n))
    (hrel : ∀ c : ι →₀ B, (c.sum fun i a ↦ a * x i) = 0 →
      (c.prod fun i a ↦ PowerSeries.mk fun n ↦ a ^ n * g i n) = 1) :
    ∃ γ : ℕ → B → B, IsPreDP (Ideal.span (Set.range x)) γ ∧ ∀ i n, γ n (x i) = g i n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«pre_of_gens» := P2M_FubiniStudyChowHeightFormula__Adr_pre_of_gens_736abc4c6c6d
