-- Prove2me | solution 2 for GroundTheory.Automorphic.Spherical.satakeHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:01.545742+00:00
-- url     : https://prove2.me/submissions/ce293570-2268-4541-988e-85c1d9924f47

import Mathlib
import Definitions.hex_c8.hex_c1.Def_GroundTheory_AutomorphicForms_SphericalPrincipal
import Definitions.hex_a2.hex_c8.Def_GroundTheory_AutomorphicForms_SphericalLaurent
import Definitions.hex_fb.hex_5c.Def_GroundTheory_AutomorphicForms_SphericalSatake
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
open MeasureTheory Matrix GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
theorem solution (h : SphericalHecke μ (F := F) (n := n)) : satakeHom μ h = satake μ h := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
