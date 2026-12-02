-- Prove2me | Theorems.hex_09.hex_6e.Thm_PositivityTheory_GreenCharacters_isCuspidal_of_isCusp
-- name    : PositivityTheory.GreenCharacters.isCuspidal_of_isCusp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:25.814573+00:00
-- url     : https://prove2.me/theorems/096e6932-2b94-5a88-aafc-7c08b3cbf4d9
-- title:
--   Green Characters: is Cuspidal of is Cusp
-- statement:
--   The Green Characters construction uses the is Cuspidal of is Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L168-L173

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

theorem PositivityTheory.GreenCharacters.isCuspidal_of_isCusp {d : ℕ} (τ : FDRep ℂ (Gn g d)) (h : IsCusp τ.character) : IsCuspidal (ZMod g) τ := by sorry
