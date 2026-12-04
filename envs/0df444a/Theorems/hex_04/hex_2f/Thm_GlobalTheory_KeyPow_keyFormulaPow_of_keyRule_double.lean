-- Prove2me | Theorems.hex_04.hex_2f.Thm_GlobalTheory_KeyPow_keyFormulaPow_of_keyRule_double
-- name    : GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_double
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:45:46.608207+00:00
-- url     : https://prove2.me/theorems/042f72c2-fd5a-5f82-b2fb-1f05fd480c3e
-- title:
--   Key Pow: key Formula Pow of key Rule double
-- statement:
--   The Key Pow construction uses the key Formula Pow of key Rule double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyFormulaPowOfKeyRuleCharZero.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyFormulaPowOfKeyRuleCharZero.lean#L32-L34

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyRuleCharHalfOfCharZero
import Definitions.hex_da.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFormulaPowOfKeyRuleCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow

theorem GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_double (hT : ThetaUnifAV) (N : ℕ → ℕ) (hN : ∀ g, 1 ≤ N g)
    (h : KeyRule (fun g => 2 * N (2 * g)) 1 charHalf) : GlobalTheory.KeyFormulaPow := by sorry
