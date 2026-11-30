-- Prove2me | Theorems.hex_17.hex_70.Thm_GlobalTheory_LemY_coeff_add_p_pow_mul_lt
-- name    : GlobalTheory.LemY.coeff_add_p_pow_mul_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:59.89403+00:00
-- url     : https://prove2.me/theorems/1770215e-5404-4e88-8e30-ec503d0144ff
-- title:
--   Lem Y: coeff add p pow mul lt
-- statement:
--   The Lem Y construction uses the coeff add p pow mul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAddPPowMulLt.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAddPPowMulLt.lean#L26-L32

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY

theorem GlobalTheory.LemY.coeff_add_p_pow_mul_lt (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p] (n k : ℕ)
    (hk : k < n) (a y : WittVector p K) : (a + (p : WittVector p K) ^ n * y).coeff k = a.coeff k := by sorry
