-- Prove2me | Theorems.hex_08.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_segreFlagIndep_homogeneous_implies_general_87d0df4d3f5d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_segreFlagIndep_homogeneous_implies_general_87d0df4d3f5d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:25.680431+00:00
-- url     : https://prove2.me/theorems/08fc52dd-6786-5ebd-977e-f7c7416a1ce0
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep segre Flag Indep homogeneous implies general 87d0df4d3f5d: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep segre Flag
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep segre Flag Indep homogeneous implies general 87d0df4d3f5d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep segre Flag Indep homogeneous implies general 87d0df4d3f5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L171-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L171-L213

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
variable (F : Type*) [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_segreFlagIndep_homogeneous_implies_general_87d0df4d3f5d (h : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.SegreFlagIndep.Statement.{u} F Ω ι) :
    SegreFlagIndep₂.Statement.{u} F Ω ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«segreFlagIndep_homogeneous_implies_general» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_segreFlagIndep_homogeneous_implies_general_87d0df4d3f5d
