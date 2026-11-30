-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.Q_map_zero_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:34.734882+00:00
-- url     : https://prove2.me/submissions/71184f78-1de5-4334-bb35-7764f61a8ce5

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal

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
    (y : P ⟶ N.X (-1)) (hy : (singleObjXSelf (.up ℤ) 0 P).inv ≫ g.f 0 = y ≫ N.d (-1) 0) :
    Q.map g = 0 := by
  have h : Homotopy g 0 := (CochainComplex.HomComplex.Cochain.equivHomotopy g 0).symm
    ⟨CochainComplex.HomComplex.Cochain.fromSingleMk (p := 0) (n := -1) y (by simp), by
      erw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk y _ 0 0 (by simp)]
      rw [← hy, CochainComplex.HomComplex.Cochain.ofHom_zero]
      refine Eq.trans ?_ (add_zero _).symm
      ext p
      by_cases hp : p = 0
      · subst hp
        erw [CochainComplex.HomComplex.Cochain.fromSingleMk_v]
        simp
      · exact (isZero_single_obj_X (.up ℤ) 0 P p hp).eq_of_src _ _⟩
  rw [Q_map_eq_of_homotopy _ h, Functor.map_zero]
end LateralTheory.E.H0Kernel
