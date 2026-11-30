-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.isOpen_intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:17.246701+00:00
-- url     : https://prove2.me/submissions/dc90cb2c-62d7-4333-86bf-1704cb674fd8

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_8d.hex_4e.Thm_GroundTheory_Automorphic_GodementSection_isOpen_adicCompletionIntegers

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
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution : IsOpen (intS (K := K) S) :=
  isOpen_set_pi Set.finite_univ fun v _ ↦ isOpen_adicCompletionIntegers v.1
end GroundTheory.Automorphic.GodementSection
