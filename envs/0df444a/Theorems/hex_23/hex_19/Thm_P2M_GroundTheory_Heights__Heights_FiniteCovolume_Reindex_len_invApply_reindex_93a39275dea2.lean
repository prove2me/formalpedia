-- Prove2me | Theorems.hex_23.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:59.591404+00:00
-- url     : https://prove2.me/theorems/2319f0f4-7c4b-59ad-8751-de94daa9e0e6
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex len inv Apply reindex 93a39275dea2: P2 M Ground Theory Heights  Heights Finite Covolume Reindex len inv Apply reindex 93a39275dea2
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex len inv Apply reindex 93a39275dea2 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex len inv Apply reindex 93a39275dea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L128-L132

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
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
variable [NumberField E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2 {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ)
    (M : Majorant h v) (g : archUnitary h v) (x : W) :
    (majReindex e M).len (invApply (archReindex h v e g) (vecAt (v.reindex e) x)) =
      M.len (invApply g (vecAt v x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«len_invApply_reindex» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_invApply_reindex_93a39275dea2
