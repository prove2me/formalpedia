-- Prove2me | solution 1 for GroundTheory.Global.normOneClassMeasure_univ_toReal_eq_classNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:49:09.857632+00:00
-- url     : https://prove2.me/submissions/fc4d71eb-ae8f-43d6-a8cf-2f439cfa2c85

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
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
open NumberField.Units
namespace GroundTheory.Global
theorem _root_.solution :
    (normOneClassMeasure K univ).toReal = 2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K *
      regulator K * classNumber K / torsionOrder K := by
  rw [normOneClassMeasure_univ_toReal_eq, dedekindZeta_residue_def]
  have h1 : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))
  have h2 : (0 : ℝ) < torsionOrder K := Nat.cast_pos.2 (torsionOrder_pos K)
  field_simp
end GroundTheory.Global
