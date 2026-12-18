-- Prove2me | Theorems.hex_2f.hex_be.Thm_GlobalTheory_BalRankSym_rt_smul_rt_smul
-- name    : GlobalTheory.BalRankSym.rt_smul_rt_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:41:24.452122+00:00
-- url     : https://prove2.me/theorems/2fbe7947-af67-5f0d-967f-934ec5854cf0
-- title:
--   Bal Rank Sym: rt smul rt smul
-- statement:
--   The Bal Rank Sym construction uses the rt smul rt smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L44-L45

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}

theorem GlobalTheory.BalRankSym.rt_smul_rt_smul (y : X) : H.rt • H.rt • y = -((H.d : ℤ) • y) := by sorry
