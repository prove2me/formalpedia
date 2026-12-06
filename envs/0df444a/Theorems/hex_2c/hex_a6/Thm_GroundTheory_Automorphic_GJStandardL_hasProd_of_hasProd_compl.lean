-- Prove2me | Theorems.hex_2c.hex_a6.Thm_GroundTheory_Automorphic_GJStandardL_hasProd_of_hasProd_compl
-- name    : GroundTheory.Automorphic.GJStandardL.hasProd_of_hasProd_compl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:35.655479+00:00
-- url     : https://prove2.me/theorems/2ca626c9-9ff3-5d58-a4d1-b74e9751f503
-- title:
--   GJStandard L: has Prod of has Prod compl
-- statement:
--   The GJStandard L construction uses the has Prod of has Prod compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEngine.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEngine.lean#L15-L31

import Mathlib
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal

theorem GroundTheory.Automorphic.GJStandardL.hasProd_of_hasProd_compl {ι : Type*} {f : ι → ℂ} {b : ℂ} (S : Finset ι)
    (h : HasProd (fun i : {i // i ∉ S} ↦ f i) b) : HasProd f ((∏ i ∈ S, f i) * b) := by sorry
