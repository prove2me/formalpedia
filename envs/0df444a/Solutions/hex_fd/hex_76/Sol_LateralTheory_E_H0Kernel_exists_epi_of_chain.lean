-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.exists_epi_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:35.127867+00:00
-- url     : https://prove2.me/submissions/88c1b814-8a13-48e3-8478-636b3c2c93aa

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Theorems.hex_c0.hex_dc.Thm_LateralTheory_E_H0Kernel_Q_map_zero_of_boundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory HomologicalComplex
namespace LateralTheory.E.H0Kernel
theorem _root_.solution {P : C} {N : CochainComplex C ℤ} (g : (single C (.up ℤ) 0).obj P ⟶ N)
    (hg : homologyMap g 0 = 0) : ∃ (T : C) (e : T ⟶ P) (_ : Epi e), ∀ (P' : C) (c : P' ⟶ T),
      Q.map ((single C (.up ℤ) 0).map (c ≫ e) ≫ g) = 0 := by
  have h0 : ((singleObjCyclesSelfIso (.up ℤ) 0 P).inv ≫ cyclesMap g 0) ≫ N.homologyπ 0 = 0 := by
    rw [Category.assoc, ← homologyπ_naturality, hg, comp_zero, comp_zero]
  obtain ⟨T, e, he, y, hy⟩ := (N.comp_homologyπ_eq_zero_iff_up_to_refinements (-1) 0 (by simp) _).1 h0
  refine ⟨T, e, he, fun P' c => Q_map_zero_of_boundary _ (c ≫ y) ?_⟩
  have := hy =≫ N.iCycles 0
  simp only [Category.assoc, cyclesMap_i, toCycles_i, singleObjCyclesSelfIso_inv_iCycles_assoc] at this
  simp [single_map_f_self, ← this]
end LateralTheory.E.H0Kernel
