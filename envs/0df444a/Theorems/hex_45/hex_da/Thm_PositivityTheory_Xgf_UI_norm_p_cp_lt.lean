-- Prove2me | Theorems.hex_45.hex_da.Thm_PositivityTheory_Xgf_UI_norm_p_cp_lt
-- name    : PositivityTheory.Xgf.UI.norm_p_cp_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:37:54.735883+00:00
-- url     : https://prove2.me/theorems/45da489c-ad1b-5c90-a0ad-220db1ecb96a
-- title:
--   UI: norm p cp lt
-- statement:
--   The UI construction uses the norm p cp lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L19-L21

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl Polynomial
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.UI
variable {p : Nat.Primes}

theorem PositivityTheory.Xgf.UI.norm_p_cp_lt : ‖((p : ℕ) : ℂ_[p])‖ < 1 := by sorry
