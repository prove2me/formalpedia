-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.map_baseMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:18:27.816864+00:00
-- url     : https://prove2.me/submissions/85ca726f-654d-489b-a7ac-a4d093d23537

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (f : R →ₐ[K] R') (X Y : Matrix ι ι (R ⊗[K] E)) :
    (X * Y).map (baseMap f) = X.map (baseMap f) * Y.map (baseMap f) :=
  Matrix.map_mul (f := (baseMap f : R ⊗[K] E →ₐ[K] R' ⊗[K] E).toRingHom)
end GroundTheory.Automorphic.Anisotropic
