-- Prove2me | Theorems.hex_1c.hex_9f.Thm_GlobalTheory_MomEmbed_monoJet_eq_listJet
-- name    : GlobalTheory.MomEmbed.monoJet_eq_listJet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:07.752435+00:00
-- url     : https://prove2.me/theorems/1c9fd926-2f07-40cc-a0d1-fe6a81811bbd
-- title:
--   Mom Embed: mono Jet eq list Jet
-- statement:
--   The Mom Embed construction uses the mono Jet eq list Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientOfFamilyZeroOffEmbedding.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientOfFamilyZeroOffEmbedding.lean#L16-L22

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_9e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientOfFamilyZeroOffEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomEmbed
open MvPolynomial
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomEmbed.monoJet_eq_listJet {κ : Type} [Fintype κ] (v : κ → V) (G : V → ℂ) (m : κ →₀ ℕ) :
    monoJet v G m = ReciprocityTheory.ChartRestriction.G.PullbackSections.lD G 0 (m.toMultiset.toList.map v) := by sorry
