-- Prove2me | solution 1 for WeilConjectures.CurveTrace.projectiveHomologyInverse_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.816023+00:00
-- url     : https://prove2.me/submissions/c9d62db8-a47a-4bdc-9988-ffff4b307848

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_8f.hex_0f.Def_WeilConjectures_CurveTrace_PerfectProjectiveHomology
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Projective R (C.homology q)]

variable (e : HomotopyEquiv (WeilConjectures.CurveTrace.projectiveHomologyComplex C) C)
  (he : e.hom = WeilConjectures.CurveTrace.projectiveHomologyInclusion C)

include he in
theorem _root_.solution (q : ℤ) :
    C.iCycles q ≫ e.inv.f q = C.homologyπ q := by
  have hh : homologyMap e.inv q ≫ homologyMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q = 𝟙 _ := by
    rw [← he, ← homologyMap_comp, e.homotopyInvHomId.homologyMap_eq, homologyMap_id]
  calc
    C.iCycles q ≫ e.inv.f q = cyclesMap e.inv q ≫
        (WeilConjectures.CurveTrace.projectiveHomologyComplex C).iCycles q := (cyclesMap_i e.inv q).symm
    _ = cyclesMap e.inv q ≫ (WeilConjectures.CurveTrace.projectiveHomologyComplex C).homologyπ q ≫
        homologyMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q := by
      rw [WeilConjectures.CurveTrace.projectiveHomologyInclusion_homology]
    _ = C.homologyπ q ≫ homologyMap e.inv q ≫
        homologyMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q := by
      rw [← homologyπ_naturality_assoc]
    _ = C.homologyπ q := by rw [hh, Category.comp_id]

end WeilConjectures.CurveTrace

end

end
