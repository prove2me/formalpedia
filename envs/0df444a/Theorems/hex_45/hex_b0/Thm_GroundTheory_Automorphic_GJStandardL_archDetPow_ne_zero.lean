-- Prove2me | Theorems.hex_45.hex_b0.Thm_GroundTheory_Automorphic_GJStandardL_archDetPow_ne_zero
-- name    : GroundTheory.Automorphic.GJStandardL.archDetPow_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:15:18.667095+00:00
-- url     : https://prove2.me/theorems/45b02d65-a22a-5c23-bd9c-ff52b60d3906
-- title:
--   GJStandard L: arch Det Pow ne zero
-- statement:
--   The GJStandard L construction uses the arch Det Pow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L197-L199

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.archDetPow_ne_zero (x : AdelicGLn.InfiniteAdelicGL K n) (s : ℂ) : archDetPow x s ≠ 0 := by sorry
