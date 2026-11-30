-- Prove2me | Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le
-- name    : PositivityTheory.Xgf.NI.norm_int_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:20:06.543252+00:00
-- url     : https://prove2.me/theorems/02ab576c-842b-46c1-873c-b9d8143b2e51
-- title:
--   NI: norm int le
-- statement:
--   The NI construction uses the norm int le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NIdeal.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NIdeal.lean#L16-L18

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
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
open PositivityTheory.Xgf.NI

theorem PositivityTheory.Xgf.NI.norm_int_le {E : Type} [Field E] [NumberField E] {p : Nat.Primes} (j : 𝓞 E →+* ℂ_[p]) (r : 𝓞 E) :
    ‖j r‖ ≤ 1 := by sorry
