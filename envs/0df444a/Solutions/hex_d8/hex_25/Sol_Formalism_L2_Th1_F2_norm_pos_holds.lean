-- Prove2me | solution 1 for Formalism.L2.Th1.F2.norm_pos_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:53.270223+00:00
-- url     : https://prove2.me/submissions/c6594954-3e48-4788-b195-5c4a4b1ecc42

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
import Theorems.hex_06.hex_a4.Thm_Formalism_L2_Th1_F2_dens_continuous
import Theorems.hex_6a.hex_ce.Thm_Formalism_L2_Th1_F2_dens_nonneg
import Theorems.hex_0f.hex_d8.Thm_Formalism_L2_Th1_F2_dens_vadd
import Theorems.hex_0f.hex_e2.Thm_Formalism_L2_Th1_F2_fd0
import Theorems.hex_ba.hex_e1.Thm_Formalism_L2_Th1_F2_norm_any_holds
import Theorems.hex_84.hex_7a.Thm_Formalism_L2_Th1_F2_area_pos_lattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution : NormPos := by
  rintro d Λ G ⟨L, rfl⟩ hG
  obtain ⟨-, hint, he⟩ := norm_any_holds d _ G _ ⟨L, rfl⟩ hG (fd0 L)
  rw [he]
  refine mul_pos (inv_pos.mpr (area_pos_lattice_holds _ ⟨L, rfl⟩)) ?_
  change 0 < ∫ z in ZSpan.fundamentalDomain L.basis, dens L.lattice.toAddSubgroup G z
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (dens_nonneg _ G)) hint]
  rw [pos_iff_ne_zero]
  intro h0
  have hinv : ∀ g : L.lattice.toAddSubgroup, g +ᵥ Function.support (dens L.lattice.toAddSubgroup G)
      = Function.support (dens L.lattice.toAddSubgroup G) := by
    intro g
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Function.mem_support, Function.mem_support, dens_vadd d _ G hG]
  have hz := (fd0 L).measure_zero_of_invariant _ hinv h0
  have hopen : IsOpen (Function.support (dens L.lattice.toAddSubgroup G)) :=
    (dens_continuous _ G hG.1.continuous).isOpen_support
  have hne : (Function.support (dens L.lattice.toAddSubgroup G)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Function.mem_support]
    unfold dens
    rw [hG.2.2, norm_one, one_pow, one_mul]
    exact (Real.exp_pos _).ne'
  exact (hopen.measure_pos volume hne).ne' hz
end Formalism.L2.Th1.F2
