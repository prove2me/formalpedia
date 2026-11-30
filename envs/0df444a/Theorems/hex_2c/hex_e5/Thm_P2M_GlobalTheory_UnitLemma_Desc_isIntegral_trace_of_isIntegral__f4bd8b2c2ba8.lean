-- Prove2me | Theorems.hex_2c.hex_e5.Thm_P2M_GlobalTheory_UnitLemma_Desc_isIntegral_trace_of_isIntegral__f4bd8b2c2ba8
-- name    : P2M_GlobalTheory_UnitLemma_Desc_isIntegral_trace_of_isIntegral__f4bd8b2c2ba8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:22.564065+00:00
-- url     : https://prove2.me/theorems/2ce5166b-19b8-53dc-92ea-d326f3a672fc
-- title:
--   P2 M Global Theory Unit Lemma Desc is Integral trace of is Integral  f4bd8b2c2ba8: P2 M Global Theory Unit Lemma Desc is Integral trace of is Integral  f4bd8b2c2ba8
-- statement:
--   The P2 M Global Theory Unit Lemma Desc is Integral trace of is Integral  f4bd8b2c2ba8 construction uses the P2 M Global Theory Unit Lemma Desc is Integral trace of is Integral  f4bd8b2c2ba8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L12-L42

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical

theorem P2M_GlobalTheory_UnitLemma_Desc_isIntegral_trace_of_isIntegral__f4bd8b2c2ba8
    (U L Ω : Type) [CommRing U] [Field L] [CommRing Ω] [Algebra U L] [Algebra L Ω] [Algebra U Ω]
    [IsScalarTower U L Ω] [Module.Finite L Ω] (ω : Ω) (h : IsIntegral U ω) :
    IsIntegral U (Algebra.trace L Ω ω) := by sorry

alias «GlobalTheory».«UnitLemma».«Desc».«isIntegral_trace_of_isIntegral'» := P2M_GlobalTheory_UnitLemma_Desc_isIntegral_trace_of_isIntegral__f4bd8b2c2ba8
