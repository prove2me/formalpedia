-- Prove2me | Theorems.hex_2a.hex_83.Thm_GlobalTheory_BalRankSym_two_mul_finrank_balForms
-- name    : GlobalTheory.BalRankSym.two_mul_finrank_balForms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:41:14.633591+00:00
-- url     : https://prove2.me/theorems/2a83ddbe-cbfd-5f38-9033-8f2f1dee12c8
-- title:
--   Bal Rank Sym: two mul finrank bal Forms
-- statement:
--   The Bal Rank Sym construction uses the two mul finrank bal Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L182-L188

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRankSym
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}

theorem GlobalTheory.BalRankSym.two_mul_finrank_balForms (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X]
    [Module.Finite ℤ X] :
    2 * Module.finrank ℤ (balForms H.bar X) = Module.finrank ℤ (GlobalTheory.BalRank.balBil H.bar X) := by sorry
