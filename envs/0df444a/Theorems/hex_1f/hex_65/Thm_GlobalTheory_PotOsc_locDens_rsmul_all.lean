-- Prove2me | Theorems.hex_1f.hex_65.Thm_GlobalTheory_PotOsc_locDens_rsmul_all
-- name    : GlobalTheory.PotOsc.locDens_rsmul_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:05.686985+00:00
-- url     : https://prove2.me/theorems/1f653298-2445-5465-8b98-33d5656300ba
-- title:
--   Pot Osc: loc Dens rsmul all
-- statement:
--   The Pot Osc construction uses the loc Dens rsmul all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundScaledPotentials.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundScaledPotentials.lean#L25-L38

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PotOsc
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.PotOsc.locDens_rsmul_all (Ψ : Fin e → LocPot X) (c : ℝ) (j : Fin A.n) (y : Fin e → ℂ) :
    locDens A (fun i => (Ψ i).rsmul c) j y = c ^ e * locDens A Ψ j y := by sorry
