-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.isClopen_integralFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:28:07.777903+00:00
-- url     : https://prove2.me/submissions/b30b00bc-5e07-4023-ada7-68e029b81629

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles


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
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution :
    IsClopen (integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) :=
  ⟨AddSubgroup.isClosed_of_isOpen (integralFiniteAdeles (𝓞 K) K).toAddSubgroup
    isOpen_integralFiniteAdeles, isOpen_integralFiniteAdeles⟩
end GroundTheory.Automorphic.GodementSection
