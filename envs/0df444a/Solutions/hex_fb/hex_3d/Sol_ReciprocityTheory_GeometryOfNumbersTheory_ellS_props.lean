-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.ellS_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:29.359271+00:00
-- url     : https://prove2.me/submissions/7dbeffc7-884c-4718-8eae-f3f86f09d36d

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
import Theorems.hex_e2.hex_ee.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gramR_posDef
import Theorems.hex_2b.hex_cf.Thm_ReciprocityTheory_GeometryOfNumbersTheory_measurePreserving_psi
import Theorems.hex_40.hex_3e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellS_eq
import Theorems.hex_32.hex_3d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellT_props
import Theorems.hex_f4.hex_79.Thm_ReciprocityTheory_GeometryOfNumbersTheory_norm_le_norm_psi
import Theorems.hex_97.hex_db.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellipsoidC_props
import Theorems.hex_e4.hex_5d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellipsoidR_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} {v : Fin r → V} (hli : LinearIndependent K v)
    (R : ℝ) : Convex ℝ (ellS h v R) ∧ (∀ y ∈ ellS h v R, -y ∈ ellS h v R) ∧
      Bornology.IsBounded (ellS h v R) ∧ MeasurableSet (ellS h v R) := by
  obtain ⟨hcv, hbd, hms⟩ := ellT_props h hli R
  have he : ellS h v R = psi K r ⁻¹' ellT h v R := ellS_eq h v R
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hcv.linear_preimage (psiL K r)
  · intro y hy
    refine ⟨fun w => ?_, fun w => ?_⟩
    · exact (ellipsoidR_props (gramR_posDef h hli w) R).2.1 _ (hy.1 w)
    · exact (ellipsoidC_props (gram_posDef h w.1.embedding hli) R).2.1 _ (hy.2 w)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbd
    refine isBounded_iff_forall_norm_le.2 ⟨C, fun y hy => ?_⟩
    rw [he] at hy
    exact (norm_le_norm_psi y).trans (hC _ hy)
  · rw [he]
    exact hms.preimage (measurePreserving_psi (K := K) r).measurable
end ReciprocityTheory.GeometryOfNumbersTheory
