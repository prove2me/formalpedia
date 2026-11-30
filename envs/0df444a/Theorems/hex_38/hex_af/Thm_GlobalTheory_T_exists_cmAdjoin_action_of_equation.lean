-- Prove2me | Theorems.hex_38.hex_af.Thm_GlobalTheory_T_exists_cmAdjoin_action_of_equation
-- name    : GlobalTheory.T.exists_cmAdjoin_action_of_equation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:51.84117+00:00
-- url     : https://prove2.me/theorems/38af4b14-3070-5f89-ba21-da7163664598
-- title:
--   T: exists cm Adjoin action of equation
-- statement:
--   The T construction uses the exists cm Adjoin action of equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmAdjoinActionOfEquationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmAdjoinActionOfEquationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmAdjoinActionOfEquation
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_fa.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmAdjoinActionOfEquationStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.T.exists_cmAdjoin_action_of_equation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (W : G ⟶ G), IsMonHom W → (W ≫ W) * (𝟙 G) ^ ((1 + H.d) / 4) = W → ∃ a : OAct (OK H) G, a.act (wK H) = W ∧ ∀ m n : ℤ, a.act ((m : OK H) + (n : OK H) * wK H) = (𝟙 G) ^ m * W ^ n := by sorry
