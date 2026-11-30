-- Prove2me | Theorems.hex_11.hex_3b.Thm_GroundTheory_Automorphic_GodementSection_archSliceMap_apply
-- name    : GroundTheory.Automorphic.GodementSection.archSliceMap_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:20:47.052309+00:00
-- url     : https://prove2.me/theorems/113bd51a-2762-53c7-aef5-d1b99236e82d
-- title:
--   Godement Section: arch Slice Map apply
-- statement:
--   The Godement Section construction uses the arch Slice Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L202-L210

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.archSliceMap_apply (g : GL (Fin 2) (InfiniteAdeleRing K)) (a : InfiniteAdeleRing K) :
    archSliceMap g (homeomorphMixedSpace K a) =
      infVec (![0, a] ᵥ* (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))) := by sorry
