-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hyp_example_4e61cbeb630d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:15.730786+00:00
-- url     : https://prove2.me/submissions/4d03240e-d4fd-4bcd-b071-4403dc06675d

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Theorems.hex_0e.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_stdLattice_isDIntegral_4ea5364f09a3
import Theorems.hex_03.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__ne_zero_f5fff9b0352a
import Theorems.hex_a9.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__isotropic_0e576574545d
import Theorems.hex_24.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__mem_60b9dab4dce5
import Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution :
    IsDIntegral (hypPlane E)
      ((stdLattice E 2).toAddSubgroup.relIndex (dual (hypPlane E) (stdLattice E 2)).toAddSubgroup)
      (stdLattice E 2) ∧
    e₀ E ∈ stdLattice E 2 ∧ e₀ E ≠ 0 ∧ (hypPlane E).h (e₀ E) (e₀ E) = 0 ∧
    orbitSet (hypPlane E) (stdLattice E 2) (e₀ E) ⊆ stdLattice E 2 ∧
    (∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E), u ≠ 0 ∧ (hypPlane E).h u u = 0) ∧
    (∀ g : unitaryGroup (hypPlane E), g ∈ stab (hypPlane E) (stdLattice E 2) →
      ∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E),
        ((g : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *ᵥ u ∈
          orbitSet (hypPlane E) (stdLattice E 2) (e₀ E)) ∧
    (∃ C : ℕ, ∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E),
      lineIndex (stdLattice E 2) u ≤ C) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := orbitSet_hyps (hypPlane E) (stdLattice E 2) (e₀ E) e₀_mem
    e₀_ne_zero e₀_isotropic
  exact ⟨stdLattice_isDIntegral, e₀_mem, e₀_ne_zero, e₀_isotropic, h2, h3, h4, h5⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
