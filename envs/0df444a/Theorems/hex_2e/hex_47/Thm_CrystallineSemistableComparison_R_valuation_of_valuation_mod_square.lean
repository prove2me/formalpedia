-- Prove2me | Theorems.hex_2e.hex_47.Thm_CrystallineSemistableComparison_R_valuation_of_valuation_mod_square
-- name    : CrystallineSemistableComparison.R.valuation_of_valuation_mod_square
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:35:00.169796+00:00
-- url     : https://prove2.me/theorems/2e475ef5-a23f-548a-9448-c3e2ce56b2cf
-- title:
--   R: valuation of valuation mod square
-- statement:
--   The R construction uses the valuation of valuation mod square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L24-L26

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]

theorem CrystallineSemistableComparison.R.valuation_of_valuation_mod_square (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S] (h : Val0 (S ⧸ Ideal.span {ϖ ^ 2})) : Val ϖ := by sorry
