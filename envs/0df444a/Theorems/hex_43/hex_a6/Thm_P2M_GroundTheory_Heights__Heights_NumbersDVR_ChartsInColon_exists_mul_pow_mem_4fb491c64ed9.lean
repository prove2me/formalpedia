-- Prove2me | Theorems.hex_43.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_exists_mul_pow_mem_4fb491c64ed9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_exists_mul_pow_mem_4fb491c64ed9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:43.601057+00:00
-- url     : https://prove2.me/theorems/43a68bdd-aa0f-5850-9059-1308e0b30620
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon exists mul pow mem 4fb491c64ed9: P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon exists mul pow mem 4fb491c64ed9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon exists mul pow mem 4fb491c64ed9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon exists mul pow mem 4fb491c64ed9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PChartsInColon.lean#L27-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PChartsInColon.lean#L27-L58

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_e1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PChartsInColon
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
noncomputable section
universe u
open scoped Pointwise
variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_exists_mul_pow_mem_4fb491c64ed9 {J : Type*} (a : J → A) (j : J) (hj : algebraMap A L (a j) ≠ 0)
    {g : L} (hg : g ∈ Algebra.adjoin A (Set.range fun k => algebraMap A L (a k) / algebraMap A L (a j))) :
    ∃ m : ℕ, g * algebraMap A L (a j) ^ m ∈
      (Submodule.map (Algebra.linearMap A L) (Ideal.span (Set.range a))) ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ChartsInColon».«exists_mul_pow_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_exists_mul_pow_mem_4fb491c64ed9
