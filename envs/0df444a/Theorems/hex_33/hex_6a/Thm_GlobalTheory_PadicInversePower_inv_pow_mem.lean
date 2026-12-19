-- Prove2me | Theorems.hex_33.hex_6a.Thm_GlobalTheory_PadicInversePower_inv_pow_mem
-- name    : GlobalTheory.PadicInversePower.inv_pow_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:50:56.523592+00:00
-- url     : https://prove2.me/theorems/336a6601-9bd4-5ac5-9048-f564001d1f70
-- title:
--   Padic Inverse Power: inv pow mem
-- statement:
--   The Padic Inverse Power construction uses the inv pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastIsUnitPadicInt.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastIsUnitPadicInt.lean#L17-L45

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastIsUnitPadicInt
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PadicInversePower
open Formalism.ConjugateSelfDual

theorem GlobalTheory.PadicInversePower.inv_pow_mem (l : ℕ) [Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l) (e r : ℕ) (x : (ZMod (l ^ r))ˣ) :
    ((((x : ZMod (l ^ r)).val : ℕ) : Formalism.ConjugateSelfDual.Qbar l) ^ e)⁻¹ ∈ UpperTheory.V.HV.Coef.O c := by sorry
