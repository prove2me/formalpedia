-- Prove2me | solution 1 for GroundTheory.Global.tendsto_mul_completedDedekindZeta_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:49:17.295166+00:00
-- url     : https://prove2.me/submissions/05232511-e572-4689-afeb-f38bbb993fa3

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_c7.hex_da.Thm_GroundTheory_Global_tendsto_mul_completedDedekindZeta_zero_volume
import Theorems.hex_46.hex_bf.Thm_GroundTheory_Global_normOneClassMeasure_univ_toReal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)
namespace GroundTheory.Global
theorem _root_.solution :
    Tendsto (fun s ↦ s * completedDedekindZeta K s) (𝓝[≠] 0)
      (𝓝 (-(((Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K : ℝ) : ℂ) *
        ((π : ℂ) ^ nrComplexPlaces K)⁻¹))) := by
  have h := tendsto_mul_completedDedekindZeta_zero_volume K
  rwa [normOneClassMeasure_univ_toReal_eq] at h
end GroundTheory.Global
