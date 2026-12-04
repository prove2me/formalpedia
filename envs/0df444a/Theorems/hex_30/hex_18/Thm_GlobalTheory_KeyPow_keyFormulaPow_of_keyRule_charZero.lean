-- Prove2me | Theorems.hex_30.hex_18.Thm_GlobalTheory_KeyPow_keyFormulaPow_of_keyRule_charZero
-- name    : GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_charZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:04.193948+00:00
-- url     : https://prove2.me/theorems/3018326e-bb2a-5aa3-81ca-cb6d601c5fda
-- title:
--   Key Pow: key Formula Pow of key Rule char Zero
-- statement:
--   The Key Pow construction uses the key Formula Pow of key Rule char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyFormulaPowOfKeyRuleCharZero.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyFormulaPowOfKeyRuleCharZero.lean#L36-L39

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

theorem GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_charZero :
    ThetaUnifAV → ReciprocityTheory.ChartRestriction.G.Key.Chi.InversionStatement →
      ∀ N : ℕ → ℕ, (∀ g, 1 ≤ N g) → GlobalTheory.KeyPow.KeyRule N 2 GlobalTheory.KeyPow.charZero' → GlobalTheory.KeyFormulaPow := by sorry
