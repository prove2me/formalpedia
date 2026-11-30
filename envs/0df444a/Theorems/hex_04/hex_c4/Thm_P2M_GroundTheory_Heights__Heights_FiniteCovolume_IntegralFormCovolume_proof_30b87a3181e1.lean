-- Prove2me | Theorems.hex_04.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T13:12:42.110988+00:00
-- url     : https://prove2.me/theorems/04c43715-4988-409f-ba56-fb300cb5948a
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Integral Form Covolume proof 30b87a3181e1: P2 M Ground Theory Heights  Heights Finite Covolume Integral Form Covolume proof 30b87a3181e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Integral Form Covolume proof 30b87a3181e1 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Integral Form Covolume proof 30b87a3181e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PIntegralFormCovolume.lean#L13-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PIntegralFormCovolume.lean#L13-L132

import Mathlib
import Definitions.hex_db.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StIntegralFormCovolume
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegralFormCovolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module MeasureTheory Matrix
noncomputable section
variable (Q V K : Type*) [AddCommGroup Q] [Module ℚ Q] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1 : IntegralFormCovolume.Statement Q V K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«IntegralFormCovolume».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1
