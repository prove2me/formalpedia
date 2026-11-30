-- Prove2me | solution 1 for Section4.RealForms.EisensteinDecomposition.existsUnique_cuspPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:37.948469+00:00
-- url     : https://prove2.me/submissions/1955c963-3b37-4482-b145-66708b29808f

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Theorems.hex_20.hex_89.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_cuspPart
import Theorems.hex_0d.hex_6c.Thm_Section4_RealForms_RealCuspForm_toRealModularForm_injective


set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition
namespace Section4.RealForms.EisensteinDecomposition
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    ∃! g : RealCuspForm (k : ℤ),
      f.1 = eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm g := by
  refine ⟨cuspPart k hkpos hk4 f, eq_eisenstein_add_cuspPart k hkpos hk4 f, ?_⟩
  intro g hg
  apply RealCuspForm.toRealModularForm_injective
  apply add_left_cancel (a := eisenstein k hkpos hk4)
  exact hg.symm.trans (eq_eisenstein_add_cuspPart k hkpos hk4 f)
end Section4.RealForms.EisensteinDecomposition
