-- Prove2me | solution 1 for GroundTheory.Automorphic.unipotentLebesgue_map_diagConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:02.823131+00:00
-- url     : https://prove2.me/submissions/fc6884a1-79c5-4af6-90a6-8ef3d93bd8a1

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Theorems.hex_00.hex_69.Thm_GroundTheory_Automorphic_diagScaleLinear_apply
import Theorems.hex_34.hex_5c.Thm_GroundTheory_Automorphic_det_diagScaleLinear
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_01.hex_fa.Thm_GroundTheory_Automorphic_continuous_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_6b.hex_77.Thm_GroundTheory_Automorphic_conj_unipotentOfCoords
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_c9.hex_0d.Thm_GroundTheory_Automorphic_iwasawaDelta_ne_zero
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


attribute [local simp] GroundTheory.Automorphic.coe_diagConj

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : diagPosSubgroup n 𝕜) :
    Measure.map (diagConj a) (unipotentLebesgue (𝕜 := 𝕜) (n := n)) =
      ((iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞))⁻¹ • unipotentLebesgue := by
  obtain ⟨x, rfl⟩ := diagPosHomeomorph.surjective a
  have e : diagConj (diagPosHomeomorph x) ∘ unipotentCoordsHomeomorph =
      unipotentCoordsHomeomorph ∘ diagScaleLinear (𝕜 := 𝕜) x := by
    funext v
    apply Subtype.ext
    simp only [Function.comp_apply, coe_diagConj, coe_diagPosHomeomorph,
      coe_unipotentCoordsHomeomorph, diagScaleLinear_apply]
    exact conj_unipotentOfCoords x v
  have hδ : (iwasawaDelta (diagPosOf x : GL n 𝕜) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (iwasawaDelta_ne_zero (diagPosSubgroup_le_upperPosSubgroup (diagPosOf_mem x)))
  rw [unipotentLebesgue, Measure.map_map (continuous_diagConj _).measurable
    unipotentCoordsHomeomorph.measurable, e, ← Measure.map_map unipotentCoordsHomeomorph.measurable
    (LinearMap.continuous_of_finiteDimensional _).measurable,
    map_linearMap_addHaar_eq_smul_addHaar _ (by rw [det_diagScaleLinear]; exact hδ),
    Measure.map_smul, det_diagScaleLinear, coe_diagPosHomeomorph]
  congr 1
  rw [abs_of_pos (inv_pos.2 (lt_of_le_of_ne (NNReal.coe_nonneg _) hδ.symm)), ← NNReal.coe_inv,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (NNReal.coe_ne_zero.1 hδ)]
end GroundTheory.Automorphic
