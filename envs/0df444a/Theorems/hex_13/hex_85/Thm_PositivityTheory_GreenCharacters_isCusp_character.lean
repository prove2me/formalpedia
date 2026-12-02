-- Prove2me | Theorems.hex_13.hex_85.Thm_PositivityTheory_GreenCharacters_isCusp_character
-- name    : PositivityTheory.GreenCharacters.isCusp_character
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:07.93932+00:00
-- url     : https://prove2.me/theorems/13859d65-8db7-5eab-a0d7-242b0efef60b
-- title:
--   Green Characters: is Cusp character
-- statement:
--   The Green Characters construction uses the is Cusp character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L158-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L158-L166

import Definitions.hex_47.hex_8b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_LabelMapNonempty
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_a9.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal rootsBar
open ReciprocityTheory.Ty.Fin GlobalTheory.GLq GlobalTheory.CompanionTheory.TyFin.CuspIff GlobalTheory.CompanionTheory.TyFin.CuspLabel
noncomputable section
open PositivityTheory PositivityTheory.GreenCharacters
variable {g : ℕ} [Fact g.Prime]

theorem PositivityTheory.GreenCharacters.isCusp_character {d : ℕ} (hd : 0 < d) (τ : FDRep ℂ (Gn g d)) (hs : Simple τ) (hc : IsCuspidal (ZMod g) τ) :
    IsCusp τ.character := by sorry
