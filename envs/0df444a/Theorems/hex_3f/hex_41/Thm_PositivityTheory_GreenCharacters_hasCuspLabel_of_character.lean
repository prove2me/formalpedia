-- Prove2me | Theorems.hex_3f.hex_41.Thm_PositivityTheory_GreenCharacters_hasCuspLabel_of_character
-- name    : PositivityTheory.GreenCharacters.hasCuspLabel_of_character
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:28.732178+00:00
-- url     : https://prove2.me/theorems/3f41e077-8d13-5e9a-9523-06a66d0699d8
-- title:
--   Green Characters: has Cusp Label of character
-- statement:
--   The Green Characters construction uses the has Cusp Label of character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L258-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L258-L266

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

theorem PositivityTheory.GreenCharacters.hasCuspLabel_of_character {K : Type} [Field K] [Fintype K] [DecidableEq K] (C : LabelConv K) {d : ℕ}
    {τ τ' : FDRep ℂ (GL (Fin d) K)} (h : τ.character = τ'.character) {P : K[X]} (hl : HasCuspLabel C τ P) :
    HasCuspLabel C τ' P := by sorry
