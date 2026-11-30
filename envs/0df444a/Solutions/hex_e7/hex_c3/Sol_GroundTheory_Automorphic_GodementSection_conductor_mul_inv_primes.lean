-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.conductor_mul_inv_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:25.4887+00:00
-- url     : https://prove2.me/submissions/7a468dc2-d445-4896-a178-a6198cba3fcb

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_04.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_not_dvd_conductor_iff
import Theorems.hex_d8.hex_68.Thm_GroundTheory_Global_IdeleGroup_not_dvd_conductor_iff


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
theorem _root_.solution (χ₁ χ₂ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hχ₁ : ∀ v, v.asIdeal ∣ χ₁.conductor → v ∈ S) (hχ₂ : ∀ v, v.asIdeal ∣ χ₂.conductor → v ∈ S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ (χ₁ * χ₂⁻¹).conductor) : v ∈ S := by
  by_contra hvS
  refine ((HeckeCharacter.not_dvd_conductor_iff _ v).2 ?_) hv
  intro a ha
  have h1 := (χ₁.not_dvd_conductor_iff v).1 (fun h ↦ hvS (hχ₁ v h)) ha
  have h2 := (χ₂.not_dvd_conductor_iff v).1 (fun h ↦ hvS (hχ₂ v h)) ha
  rw [MonoidHom.mem_ker] at h1 h2 ⊢
  change χ₁.toIdele (finiteEmbedding v a) * (χ₂.toIdele (finiteEmbedding v a))⁻¹ = 1
  change χ₁.toIdele (finiteEmbedding v a) = 1 at h1
  change χ₂.toIdele (finiteEmbedding v a) = 1 at h2
  rw [h1, h2, inv_one, mul_one]
end GroundTheory.Automorphic.GodementSection
