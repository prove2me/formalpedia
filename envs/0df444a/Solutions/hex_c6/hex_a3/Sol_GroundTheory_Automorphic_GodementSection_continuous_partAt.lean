-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.continuous_partAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:48.969309+00:00
-- url     : https://prove2.me/submissions/b64d1873-2829-494d-9476-aa30155dc94a

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_66.hex_66.Thm_GroundTheory_Automorphic_GodementSection_partAt_apply
import Theorems.hex_b3.hex_82.Thm_GroundTheory_Global_IdeleGroup_continuous_finiteComponent
import Theorems.hex_8c.hex_39.Thm_GroundTheory_Global_IdeleGroup_continuous_finiteUnitsSingle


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
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (partAt (K := K) S) := by
  have h : ⇑(partAt (K := K) S) = fun b ↦ ∏ v ∈ S, finiteUnitsSingle v (finiteComponent v b) :=
    funext (partAt_apply S)
  rw [h]
  exact continuous_finsetProd _ fun v _ ↦
    (continuous_finiteUnitsSingle v).comp (continuous_finiteComponent v)
end GroundTheory.Automorphic.GodementSection
