-- Prove2me | Theorems.hex_16.hex_92.Thm_GlobalTheory_EtC_InjFlat_zmod_mul_eq_zero
-- name    : GlobalTheory.EtC.InjFlat.zmod_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:40.614504+00:00
-- url     : https://prove2.me/theorems/1692badb-0f50-5203-abe2-e48611c45f89
-- title:
--   Inj Flat: zmod mul eq zero
-- statement:
--   The Inj Flat construction uses the zmod mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionsOfInjectiveZmodEtaleSheaf.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionsOfInjectiveZmodEtaleSheaf.lean#L43-L52

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjFlat

theorem GlobalTheory.EtC.InjFlat.zmod_mul_eq_zero (q d e : ℕ) [NeZero q] (hde : d * e = q) (z : ZMod q) (hz : (e : ZMod q) * z = 0) :
    ∃ c : ZMod q, z = c * d := by sorry
