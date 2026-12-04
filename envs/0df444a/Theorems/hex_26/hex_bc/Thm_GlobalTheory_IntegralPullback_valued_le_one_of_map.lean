-- Prove2me | Theorems.hex_26.hex_bc.Thm_GlobalTheory_IntegralPullback_valued_le_one_of_map
-- name    : GlobalTheory.IntegralPullback.valued_le_one_of_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:40:52.706633+00:00
-- url     : https://prove2.me/theorems/26bc792d-9731-5b30-a7c5-b5c372ae1d2a
-- title:
--   Integral Pullback: valued le one of map
-- statement:
--   The Integral Pullback construction uses the valued le one of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralGLPullbackContinuousRingEquiv.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralGLPullbackContinuousRingEquiv.lean#L11-L40

import Mathlib
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedNeBotOfFixedVector
import Definitions.hex_3b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralGLPullbackContinuousRingEquiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IntegralPullback
open Filter Topology ValuativeRel

theorem GlobalTheory.IntegralPullback.valued_le_one_of_map {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
    (c : v.adicCompletion F ≃+* w.adicCompletion E) (hc : Continuous c) (z : v.adicCompletion F)
    (hz : Valued.v (c z) ≤ 1) : Valued.v z ≤ 1 := by sorry
