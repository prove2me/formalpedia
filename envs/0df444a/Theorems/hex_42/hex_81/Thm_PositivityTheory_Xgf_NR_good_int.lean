-- Prove2me | Theorems.hex_42.hex_81.Thm_PositivityTheory_Xgf_NR_good_int
-- name    : PositivityTheory.Xgf.NR.good_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:15.203861+00:00
-- url     : https://prove2.me/theorems/42812587-e6f9-4b67-a251-458191dcbfe3
-- title:
--   NR: good int
-- statement:
--   The NR construction uses the good int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L80-L83

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR

theorem PositivityTheory.Xgf.NR.good_int (z : ℤ) (hz : z ≠ 0) : Good z := by sorry
