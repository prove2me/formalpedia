-- Prove2me | Theorems.hex_20.hex_b1.Thm_GroundTheory_Automorphic_GodementSection_integralInd2_mem
-- name    : GroundTheory.Automorphic.GodementSection.integralInd2_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:39.172199+00:00
-- url     : https://prove2.me/theorems/20b15c58-b4f8-514d-882b-8498c2737d41
-- title:
--   Godement Section: integral Ind2 mem
-- statement:
--   The Godement Section construction uses the integral Ind2 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L42-L43

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.integralInd2_mem : integralInd2 K ∈ finiteSchwartzBruhat2 K := by sorry
