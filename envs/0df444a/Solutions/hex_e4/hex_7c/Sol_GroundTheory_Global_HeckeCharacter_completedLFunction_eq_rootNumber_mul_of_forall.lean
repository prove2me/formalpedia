-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_eq_rootNumber_mul_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:55.366488+00:00
-- url     : https://prove2.me/submissions/5cb67edd-78d1-41d4-bbab-f760888346f4

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Theorems.hex_fd.hex_25.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq_rootNumber_mul
import Theorems.hex_29.hex_e4.Thm_GroundTheory_Global_archExponent_eq_of_forall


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
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hs₀ : s ≠ -((τ : ℂ) * I))
    (hs₁ : s ≠ 1 - (τ : ℂ) * I) :
    χ.completedLFunction s = χ.rootNumber * χ⁻¹.completedLFunction (1 - s) := by
  refine χ.completedLFunction_eq_rootNumber_mul fun τ' hτ' ↦ ?_
  have h : τ' = τ := by
    rw [← archExponent_eq_of_forall hτ' (Classical.arbitrary _),
      archExponent_eq_of_forall hτ (Classical.arbitrary _)]
  subst h
  exact ⟨hs₀, hs₁⟩
end GroundTheory.Global.HeckeCharacter
