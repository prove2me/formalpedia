-- Prove2me | solution 1 for GroundTheory.Global.tendsto_sub_one_mul_completedDedekindZeta_rootNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:59:13.751656+00:00
-- url     : https://prove2.me/submissions/5bedf5db-bdbe-4abe-a6fa-6b700303ed33

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_c7.hex_da.Thm_GroundTheory_Global_tendsto_mul_completedDedekindZeta_zero_volume
import Theorems.hex_7b.hex_42.Thm_GroundTheory_Global_completedDedekindZeta_eq_rootNumber_mul
import Theorems.hex_39.hex_f1.Thm_GroundTheory_Global_tendsto_one_sub_nhdsNE_one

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
    Tendsto (fun s ↦ (s - 1) * completedDedekindZeta K s) (𝓝[≠] 1)
      (𝓝 ((1 : HeckeCharacter K).rootNumber *
        (((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹))) := by
  have h := ((tendsto_mul_completedDedekindZeta_zero_volume K).comp
    tendsto_one_sub_nhdsNE_one).const_mul (-(1 : HeckeCharacter K).rootNumber)
  rw [show -(1 : HeckeCharacter K).rootNumber * -(((normOneClassMeasure K univ).toReal : ℂ) *
    ((π : ℂ) ^ nrComplexPlaces K)⁻¹) = (1 : HeckeCharacter K).rootNumber *
      (((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹) by ring] at h
  refine h.congr' ?_
  have h0 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_compl_singleton.mem_nhds one_ne_zero)
  filter_upwards [h0, self_mem_nhdsWithin] with s hs₀ hs₁
  rw [Function.comp_apply, completedDedekindZeta_eq_rootNumber_mul K hs₀ hs₁]
  ring
end GroundTheory.Global
