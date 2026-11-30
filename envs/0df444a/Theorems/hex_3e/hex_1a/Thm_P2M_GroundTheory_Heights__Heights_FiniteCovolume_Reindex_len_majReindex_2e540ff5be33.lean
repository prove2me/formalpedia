-- Prove2me | Theorems.hex_3e.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_majReindex_2e540ff5be33
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_majReindex_2e540ff5be33
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:50:17.721601+00:00
-- url     : https://prove2.me/theorems/3e1a0f97-bf05-494f-a05e-1fa31945b893
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex len maj Reindex 2e540ff5be33: P2 M Ground Theory Heights  Heights Finite Covolume Reindex len maj Reindex 2e540ff5be33
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex len maj Reindex 2e540ff5be33 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex len maj Reindex 2e540ff5be33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L114-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L114-L126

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_majReindex_2e540ff5be33 {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ)
    (M : Majorant h v) (y : InfinitePlace E → ι → ℂ) :
    (majReindex e M).len (fun w => y w ∘ e.symm) = M.len y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«len_majReindex» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_len_majReindex_2e540ff5be33
