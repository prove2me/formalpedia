-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.mk_mem_cosetSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:08.299442+00:00
-- url     : https://prove2.me/submissions/30ab5c9f-0283-45de-b7b5-b760e38cff3c

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out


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
theorem _root_.solution {h : SphericalHecke μ (F := F) (n := n)} {g : GL (Fin n) F}
    (hg : (h : HeckeAlgebra μ) g ≠ 0) :
    (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n) ∈ cosetSupport h := by
  by_contra hx
  exact hg (by rw [← apply_out h g]; exact apply_out_eq_zero hx)
end GroundTheory.Automorphic.Spherical
