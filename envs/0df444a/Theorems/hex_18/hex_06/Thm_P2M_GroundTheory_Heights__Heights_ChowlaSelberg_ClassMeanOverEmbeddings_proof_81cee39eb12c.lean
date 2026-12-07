-- Prove2me | Theorems.hex_18.hex_06.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMeanOverEmbeddings_proof_81cee39eb12c
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMeanOverEmbeddings_proof_81cee39eb12c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:26.880956+00:00
-- url     : https://prove2.me/theorems/1806dc67-206f-53ed-aae6-b5e1c51d122f
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean Over Embeddings proof 81cee39eb12c: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean Over Embeddings proof 81cee39eb12c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean Over Embeddings proof 81cee39eb12c construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean Over Embeddings proof 81cee39eb12c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMeanOverEmbeddings.lean#L15-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMeanOverEmbeddings.lean#L15-L92

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_a0.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMeanOverEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMeanOverEmbeddings_proof_81cee39eb12c (S : PrimeDiscriminant K) (F : CMFamily K)
    (hMean : MeanOverEmbeddings.Statement S F) (hScale : PhScale.Statement)
    (hConj : PhConj.Statement) : ClassMeanOverEmbeddings.Statement S F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMeanOverEmbeddings».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMeanOverEmbeddings_proof_81cee39eb12c
