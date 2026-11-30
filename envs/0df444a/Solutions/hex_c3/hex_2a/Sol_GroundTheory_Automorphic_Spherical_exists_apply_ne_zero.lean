-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_apply_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:51.105884+00:00
-- url     : https://prove2.me/submissions/8aaa2b4c-b6e2-4355-95e6-870497f155cc

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {h : SphericalHecke μ (F := F) (n := n)} (hne : h ≠ 0) :
    ∃ g, (h : HeckeAlgebra μ) g ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne (HeckeAlgebraLevel.ext _ _ (HeckeAlgebra.ext fun x => by
    rw [hall x, HeckeAlgebraLevel.val_zero, HeckeAlgebra.coe_zero, Pi.zero_apply]))
end GroundTheory.Automorphic.Spherical
