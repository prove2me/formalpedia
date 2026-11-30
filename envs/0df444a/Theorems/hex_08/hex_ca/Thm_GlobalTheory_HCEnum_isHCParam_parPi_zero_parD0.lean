-- Prove2me | Theorems.hex_08.hex_ca.Thm_GlobalTheory_HCEnum_isHCParam_parPi_zero_parD0
-- name    : GlobalTheory.HCEnum.isHCParam_parPi_zero_parD0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:58.384134+00:00
-- url     : https://prove2.me/theorems/08cab7fe-19a5-48be-9d23-3a5f96359c3e
-- title:
--   HCEnum: is HCParam par Pi zero par D0
-- statement:
--   The HCEnum construction uses the is HCParam par Pi zero par D0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarishChandraParamOfEven.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarishChandraParamOfEven.lean#L10-L47

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraParamOfEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.HCEnum
open GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData

theorem GlobalTheory.HCEnum.isHCParam_parPi_zero_parD0 : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ}
    {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool}, Even G.k → Even G.m → n + 1 = G.k + G.m →
    IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → Formalism.QuantumDeterminants.IsHCParam lam ∧ Formalism.QuantumDeterminants.IsHCParam mu := by sorry
