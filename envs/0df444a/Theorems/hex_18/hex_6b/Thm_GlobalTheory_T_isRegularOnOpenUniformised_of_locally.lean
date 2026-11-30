-- Prove2me | Theorems.hex_18.hex_6b.Thm_GlobalTheory_T_isRegularOnOpenUniformised_of_locally
-- name    : GlobalTheory.T.isRegularOnOpenUniformised_of_locally
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:35.404137+00:00
-- url     : https://prove2.me/theorems/186be267-ccba-528c-bd69-04964bb6c2f3
-- title:
--   T: is Regular On Open Uniformised of locally
-- statement:
--   The T construction uses the is Regular On Open Uniformised of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularOnOpenUniformisedOfLocallyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularOnOpenUniformisedOfLocallyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocally
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocallyStatement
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

theorem GlobalTheory.T.isRegularOnOpenUniformised_of_locally : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (U : A.left.Opens) (k : (Fin g → ℂ) → ℂ), (∀ z ∈ pre u.ex U, ∃ W : A.left.Opens, W ≤ U ∧ z ∈ pre u.ex W ∧ IsReg u.ex W k) → IsReg u.ex U k := by sorry
