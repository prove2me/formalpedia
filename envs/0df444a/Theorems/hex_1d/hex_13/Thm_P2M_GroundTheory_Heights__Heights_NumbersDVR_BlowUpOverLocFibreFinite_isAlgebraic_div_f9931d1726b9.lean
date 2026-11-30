-- Prove2me | Theorems.hex_1d.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isAlgebraic_div_f9931d1726b9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isAlgebraic_div_f9931d1726b9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:59.493159+00:00
-- url     : https://prove2.me/theorems/1d132bff-a9b2-5088-9699-03f503b15453
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite is Algebraic div f9931d1726b9: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite is Algebraic
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite is Algebraic div f9931d1726b9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite is Algebraic div f9931d1726b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L25-L32

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isAlgebraic_div_f9931d1726b9 {A L : Type*} [CommRing A] [Field L] [Algebra A L] (a b : A)
    (hb : algebraMap A L b ≠ 0) : IsAlgebraic A (algebraMap A L a / algebraMap A L b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocFibreFinite».«isAlgebraic_div» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isAlgebraic_div_f9931d1726b9
