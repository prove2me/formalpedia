-- Prove2me | Theorems.hex_2f.hex_a2.Thm_GlobalTheory_T_thetaKeyRule_pow_complex
-- name    : GlobalTheory.T.thetaKeyRule_pow_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:39.083879+00:00
-- url     : https://prove2.me/theorems/2fa22637-9e64-5037-bcef-c6e7dd0b85e6
-- title:
--   T: theta Key Rule pow complex
-- statement:
--   The T construction uses the theta Key Rule pow complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaKeyRulePowComplexStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaKeyRulePowComplexStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRulePowComplex
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_32.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRulePowComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaKeyRule_pow_complex : ∀ κ : Rule, Homog (fun _ => 1) κ → ThetaOne κ → ∀ (x y : KeyIn ℂ) (j : ℕ), GlobalTheory.KeyPow.IsKeyPow y x j → κ ℂ y = κ ℂ x ^ j := by sorry
