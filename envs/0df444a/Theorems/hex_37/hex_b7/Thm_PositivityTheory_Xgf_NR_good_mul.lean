-- Prove2me | Theorems.hex_37.hex_b7.Thm_PositivityTheory_Xgf_NR_good_mul
-- name    : PositivityTheory.Xgf.NR.good_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:56.371835+00:00
-- url     : https://prove2.me/theorems/37b7ed48-eca3-477b-91f5-6659fdf05312
-- title:
--   NR: good mul
-- statement:
--   The NR construction uses the good mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L17-L29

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

theorem PositivityTheory.Xgf.NR.good_mul {x y : ℚ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : Good x) (hy : Good y) : Good (x * y) := by sorry
