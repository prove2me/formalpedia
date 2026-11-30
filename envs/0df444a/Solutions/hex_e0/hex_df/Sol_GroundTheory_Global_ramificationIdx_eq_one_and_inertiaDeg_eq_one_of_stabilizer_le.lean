-- Prove2me | solution 1 for GroundTheory.Global.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:54.417651+00:00
-- url     : https://prove2.me/submissions/c55dcb5a-949b-4fd9-9d2b-0f3df37d28dd

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Theorems.hex_73.hex_a8.Thm_GroundTheory_Global_card_stabilizer_fixedField_eq
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (H : Subgroup Gal(L/K))
    (v : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 (fixedField H)))
    (w : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver w'.asIdeal]
    (hD : MulAction.stabilizer Gal(L/K) w.asIdeal ≤ H) :
    w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.asIdeal w'.asIdeal v.asIdeal
  have h1 := card_decompositionGroup v w
  have h2 := card_decompositionGroup w' w
  rw [card_stabilizer_fixedField_eq H w hD] at h2
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) w'.asIdeal w.asIdeal,
    Ideal.inertiaDeg_tower (R := 𝓞 K) w'.asIdeal w.asIdeal, h2] at h1
  have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 (fixedField H)) *
      w.asIdeal.inertiaDeg (𝓞 (fixedField H)) := by
    rw [← h2]
    exact Nat.card_pos
  have key : w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) *
      (w.asIdeal.ramificationIdx (𝓞 (fixedField H)) * w.asIdeal.inertiaDeg (𝓞 (fixedField H))) =
      1 * (w.asIdeal.ramificationIdx (𝓞 (fixedField H)) *
        w.asIdeal.inertiaDeg (𝓞 (fixedField H))) := by
    rw [one_mul]
    conv_rhs => rw [h1]
    ring
  exact mul_eq_one.1 (Nat.eq_of_mul_eq_mul_right hpos key)
end GroundTheory.Global
