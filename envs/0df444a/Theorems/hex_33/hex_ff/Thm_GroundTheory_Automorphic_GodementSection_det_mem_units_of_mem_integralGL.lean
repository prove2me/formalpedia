-- Prove2me | Theorems.hex_33.hex_ff.Thm_GroundTheory_Automorphic_GodementSection_det_mem_units_of_mem_integralGL
-- name    : GroundTheory.Automorphic.GodementSection.det_mem_units_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:21.641301+00:00
-- url     : https://prove2.me/theorems/33ffbd14-bc19-5b6f-8d7f-342abc049e4e
-- title:
--   Godement Section: det mem units of mem integral GL
-- statement:
--   The Godement Section construction uses the det mem units of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L658-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L658-L675

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.det_mem_units_of_mem_integralGL {v : HeightOneSpectrum (𝓞 K)}
    {k : GL (Fin 2) (v.adicCompletion K)} (hk : k ∈ GLnLocal.integralGL (v.adicCompletion K) 2) :
    Matrix.GeneralLinearGroup.det k ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by sorry
