-- Prove2me | Theorems.hex_07.hex_72.Thm_GlobalTheory_T_classFunction_acts_by_scalar_on_irrChar
-- name    : GlobalTheory.T.classFunction_acts_by_scalar_on_irrChar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:16:15.448858+00:00
-- url     : https://prove2.me/theorems/07723ec2-64f6-4dee-b22d-8fdc404ef196
-- title:
--   T: class Function acts by scalar on irr Char
-- statement:
--   The T construction uses the class Function acts by scalar on irr Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassFunctionActsByScalarOnIrrCharStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassFunctionActsByScalarOnIrrCharStatement.lean#L7-L8

import Mathlib
import Definitions.hex_66.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionActsByScalarOnIrrChar
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_fc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionActsByScalarOnIrrCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.classFunction_acts_by_scalar_on_irrChar : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] (e : MonoidAlgebra ℂ G), (∀ x y : G, e.coeff (y * x * y⁻¹) = e.coeff x) → ∀ (ψ : G → ℂ), ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ → ∀ x : G, ψ 1 * ∑ g, e.coeff g * ψ (g * x) = (∑ g, e.coeff g * ψ g) * ψ x := by sorry
