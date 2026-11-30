-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.mem_integralFiniteAdeles_iff_adeleAtS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:51.600375+00:00
-- url     : https://prove2.me/submissions/7dfab1be-cc8f-403d-a70f-851554239ede

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles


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
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (x : FiniteAdeleRing (𝓞 K) K) :
    x ∈ integralFiniteAdeles (𝓞 K) K ↔ adeleAtS S x ∈ intS S ∧ x ∈ awayIntegral S := by
  rw [mem_integralFiniteAdeles]
  constructor
  · intro h
    exact ⟨fun v _ ↦ h v.1, fun v _ ↦ h v⟩
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ S
    · exact h1 ⟨v, hv⟩ (Set.mem_univ _)
    · exact h2 v hv
end GroundTheory.Automorphic.GodementSection
