-- Prove2me | solution 1 for BrownOzawa41.Regular.faithful
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:54.708596+00:00
-- url     : https://prove2.me/submissions/6afc7fc6-6e88-4e62-8f5d-ffd67bc4deb1

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419
import Theorems.hex_34.hex_6d.Thm_BrownOzawa41_faithful
import Theorems.hex_df.hex_68.Thm_BrownOzawa41_FourierModel_faithful_iff
import Theorems.hex_5e.hex_55.Thm_BrownOzawa41_Regular_separates

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
variable [PartialOrder A] [StarOrderedRing A]
theorem solution (T : Cross ρ G) :
    (concrete ρ hρ).E (star T * T) = 0 ↔ T = 0 := by
  refine ⟨((concrete ρ hρ).faithful_iff.mpr (separates ρ hρ)) T, ?_⟩
  rintro rfl
  simp
