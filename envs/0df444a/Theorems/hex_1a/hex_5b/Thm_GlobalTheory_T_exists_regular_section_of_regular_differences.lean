-- Prove2me | Theorems.hex_1a.hex_5b.Thm_GlobalTheory_T_exists_regular_section_of_regular_differences
-- name    : GlobalTheory.T.exists_regular_section_of_regular_differences
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:46.255768+00:00
-- url     : https://prove2.me/theorems/1a5be013-eae8-50af-a407-2808df026887
-- title:
--   T: exists regular section of regular differences
-- statement:
--   The T construction uses the exists regular section of regular differences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularSectionOfRegularDifferencesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularSectionOfRegularDifferencesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularSectionOfRegularDifferences
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularSectionOfRegularDifferencesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_regular_section_of_regular_differences : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (K : Type) (W : K → A.left.Opens) (h : K → (Fin g → ℂ) → ℂ), ⨆ i, W i = ⊤ → (∀ i j, IsReg u.ex (W i ⊓ W j) (h i - h j)) → ∀ U : A.left.affineOpens, ∃ k : (Fin g → ℂ) → ℂ, ∀ i, IsReg u.ex (U.1 ⊓ W i) (k - h i) := by sorry
