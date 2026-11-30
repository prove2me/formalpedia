-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.asIdeal_dvd_idealOfExponents_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:36:19.531963+00:00
-- url     : https://prove2.me/submissions/0530ea01-c840-4a3c-868c-fa4164f7037f

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_01.hex_a9.Thm_GroundTheory_Global_HeckeCharacter_count_idealOfExponents
import Theorems.hex_8f.hex_3b.Thm_GroundTheory_Global_HeckeCharacter_idealOfExponents_ne_bot
import Theorems.hex_b0.hex_54.Thm_GroundTheory_Global_count_coeIdeal_eq_multiplicity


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
theorem _root_.solution {n : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hn : ∀ v, 0 ≤ n v)
    (v : HeightOneSpectrum (𝓞 K)) : v.asIdeal ∣ idealOfExponents n ↔ n v ≠ 0 := by
  have hI0 := HeckeCharacter.idealOfExponents_ne_bot hn
  have hc := count_coeIdeal_eq_multiplicity (K := K) v hI0
  rw [HeckeCharacter.count_idealOfExponents hn] at hc
  constructor
  · intro h
    have := multiplicity_pos_of_dvd h
    omega
  · intro h
    refine dvd_of_multiplicity_pos ?_
    have := hn v
    omega
end GroundTheory.Automorphic.GodementSection
