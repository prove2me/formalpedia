-- Prove2me | Theorems.hex_37.hex_bd.Thm_PositivityTheory_Xgf_NI_logIdeal_eq
-- name    : PositivityTheory.Xgf.NI.logIdeal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:21:52.626511+00:00
-- url     : https://prove2.me/theorems/37bdcb24-8584-440b-bb21-f6728c63ca02
-- title:
--   NI: log Ideal eq
-- statement:
--   The NI construction uses the log Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NIdeal.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NIdeal.lean#L20-L25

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

theorem PositivityTheory.Xgf.NI.logIdeal_eq {E : Type} [Field E] [NumberField E] {p : Nat.Primes} (j : 𝓞 E →+* ℂ_[p]) (I : Ideal (𝓞 E))
    {a : 𝓞 E} (ha : a ∈ I) (h : ∀ b ∈ I, ‖j b‖ ≤ ‖j a‖) : logIdeal j I = Real.log ‖j a‖ := by sorry
