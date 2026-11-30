-- Prove2me | solution 1 for GroundTheory.Global.under_mem_deuringSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:43.112049+00:00
-- url     : https://prove2.me/submissions/7e12e05f-eab7-487b-8421-3d79c972ce13

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Theorems.hex_b0.hex_57.Thm_GroundTheory_Global_restrictScalars_galFixedZpowers
import Theorems.hex_d8.hex_29.Thm_GroundTheory_Global_arithFrobAt_eq_of_isArithFrobAt
import Theorems.hex_b6.hex_1a.Thm_GroundTheory_Global_eq_of_under_eq_of_le_stabilizer
import Theorems.hex_1b.hex_f4.Thm_GroundTheory_Global_isArithFrobAt_restrictScalars_iff
import Theorems.hex_e0.hex_df.Thm_GroundTheory_Global_ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le
import Theorems.hex_76.hex_87.Thm_GroundTheory_Global_stabilizer_eq_zpowers_arithFrobAt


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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L))
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) (hσ : arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ) :
    HeightOneSpectrum.under (𝓞 (fixedField (Subgroup.zpowers σ))) w ∈ deuringSet σ := by
  set u := HeightOneSpectrum.under (𝓞 (fixedField (Subgroup.zpowers σ))) w with hudef
  have hD : MulAction.stabilizer Gal(L/K) w.asIdeal = Subgroup.zpowers σ := by
    rw [stabilizer_eq_zpowers_arithFrobAt (below K w) w he, hσ]
  have hwu : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have huv : u.asIdeal.LiesOver (below K w).asIdeal :=
    ⟨by rw [hudef, HeightOneSpectrum.under_asIdeal, Ideal.under_under]; rfl⟩
  have hf := ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le (Subgroup.zpowers σ)
    (below K w) u w hD.le
  refine ⟨hf.2, fun w' hw' ↦ ?_⟩
  have hw'w : w' = w := eq_of_under_eq_of_le_stabilizer (Subgroup.zpowers σ) w w' hD.ge
    (by rw [← hw'.over, ← hwu.over])
  subst w'
  refine ⟨he, arithFrobAt_eq_of_isArithFrobAt w ?_ ?_⟩
  · have := Ideal.ramificationIdx_tower (R := 𝓞 K) u.asIdeal w.asIdeal
    rw [he] at this
    exact (mul_eq_one.1 this.symm).2
  · rw [← isArithFrobAt_restrictScalars_iff (fixedField (Subgroup.zpowers σ)) w hf.2,
      restrictScalars_galFixedZpowers, ← hσ]
    exact IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal
end GroundTheory.Global
