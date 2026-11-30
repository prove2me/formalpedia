-- Prove2me | Theorems.hex_3f.hex_30.Thm_GroundTheory_Automorphic_GodementSection_coe_valuationInteger_eq
-- name    : GroundTheory.Automorphic.GodementSection.coe_valuationInteger_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:20:49.416129+00:00
-- url     : https://prove2.me/theorems/3f3027ba-05fb-5df4-804f-7e804a1d31ae
-- title:
--   Godement Section: coe valuation Integer eq
-- statement:
--   The Godement Section construction uses the coe valuation Integer eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L93-L96

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise ValuativeRel
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.Automorphic.GodementSection.coe_valuationInteger_eq (v : HeightOneSpectrum (𝓞 K)) :
    (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) = v.adicCompletionIntegers K := by sorry
