-- Prove2me | Theorems.hex_37.hex_d6.Thm_GlobalTheory_GaugeEx_multipliable_subtype_of_summable_abs
-- name    : GlobalTheory.GaugeEx.multipliable_subtype_of_summable_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:51.325843+00:00
-- url     : https://prove2.me/theorems/37d6d346-8f8e-5003-8ca7-9a370cf9c7c8
-- title:
--   Gauge Ex: multipliable subtype of summable abs
-- statement:
--   The Gauge Ex construction uses the multipliable subtype of summable abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TailProdMulOfLatticeMassMul.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TailProdMulOfLatticeMassMul.lean#L19-L25

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_fb.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.multipliable_subtype_of_summable_abs {ι : Type} {a : ι → ℝ}
    (ha : Summable fun v => |a v - 1|) (p : ι → Prop) :
    Multipliable fun v : {v // p v} => a v.1 := by sorry
