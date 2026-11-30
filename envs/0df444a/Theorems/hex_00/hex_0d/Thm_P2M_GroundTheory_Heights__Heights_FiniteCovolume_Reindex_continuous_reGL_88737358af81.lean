-- Prove2me | Theorems.hex_00.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:49:16.712525+00:00
-- url     : https://prove2.me/theorems/000ddeb0-d6be-5f60-8170-32f0e9b9c947
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous re GL 88737358af81: P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous re GL 88737358af81
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous re GL 88737358af81 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous re GL 88737358af81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L30-L31

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81 (e : ι ≃ κ) : Continuous (reGL e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«continuous_reGL» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81
