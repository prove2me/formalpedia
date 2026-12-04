-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_eq_rootNumber_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:30:35.180978+00:00
-- url     : https://prove2.me/submissions/92f5a694-7455-416d-ab0b-6d096770ee37

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_d1.hex_1b.Thm_GroundTheory_Global_HeckeCharacter_toFractionalIdeal_conductorDifferentIdele
import Theorems.hex_38.hex_63.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq_rootNumber_mul_of_eq
import Theorems.hex_0e.hex_1d.Thm_GroundTheory_Global_HeckeCharacter_tateZeta_adelicFourier_testFunction
import Theorems.hex_51.hex_5e.Thm_GroundTheory_Global_HeckeCharacter_tateZeta_adelicFourier_testFunction_of_forall
import Theorems.hex_e1.hex_ed.Thm_GroundTheory_Global_forall_normOne_eq_one_iff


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
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ}
    (hs : ∀ τ : ℝ, (∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)) →
        s ≠ -((τ : ℂ) * I) ∧ s ≠ 1 - (τ : ℂ) * I) :
    χ.completedLFunction s = χ.rootNumber * χ⁻¹.completedLFunction (1 - s) := by
  refine χ.completedLFunction_eq_rootNumber_mul_of_eq ?_
  by_cases hχ : ∃ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) ≠ 1
  · exact χ.tateZeta_adelicFourier_testFunction χ.toFractionalIdeal_conductorDifferentIdele hχ _
  · push Not at hχ
    obtain ⟨τ, hτ⟩ := (forall_normOne_eq_one_iff χ).1 hχ
    obtain ⟨h0, h1⟩ := hs τ hτ
    refine χ.tateZeta_adelicFourier_testFunction_of_forall
      χ.toFractionalIdeal_conductorDifferentIdele hτ (fun h ↦ h1 ?_) (fun h ↦ h0 ?_)
    · linear_combination -h
    · linear_combination -h
end GroundTheory.Global.HeckeCharacter
