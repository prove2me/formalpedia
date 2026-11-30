-- Prove2me | Theorems.hex_0d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_mem_gaussL_da7a7ecc3276
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_mem_gaussL_da7a7ecc3276
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:55.149723+00:00
-- url     : https://prove2.me/theorems/0d8e33bd-ff4d-556c-a9eb-3ae685c2374f
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Gauss mem gauss L da7a7ecc3276: P2 M Ground Theory Heights  Heights Nine Statements Gauss mem gauss L da7a7ecc3276
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Gauss mem gauss L da7a7ecc3276 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Gauss mem gauss L da7a7ecc3276 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GaussCM.lean#L195-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GaussCM.lean#L195-L195

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GroundTheory.Heights₂.Heights.NineStatements.Gauss
open NumberField Polynomial
open scoped Matrix ComplexConjugate

theorem P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_mem_gaussL_da7a7ecc3276 {x : Fin 2 → Em} : x ∈ gaussL ↔ ∀ a, IsIntegral ℤ (x a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«Gauss».«mem_gaussL» := P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_mem_gaussL_da7a7ecc3276
