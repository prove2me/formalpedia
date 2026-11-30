-- Prove2me | solution 1 for GlobalTheory.T.thetaKeyRule_valuationUnit_of_functorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:51.045129+00:00
-- url     : https://prove2.me/submissions/0c839992-6a69-4e06-9673-6ed106e4900e

import Mathlib
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorial
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
import Theorems.hex_ec.hex_68.Thm_GlobalTheory_KeyValUnit_valUnit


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ κ : Rule, Funct κ → UnitSp κ → ValUnit κ := by
  first | exact @GlobalTheory.KeyValUnit.valUnit | exact GlobalTheory.KeyValUnit.valUnit | (intros; apply GlobalTheory.KeyValUnit.valUnit <;> assumption)
end _root_.GlobalTheory.T
