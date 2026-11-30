-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.cstar_mul_baseMatrix_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:30:15.793621+00:00
-- url     : https://prove2.me/submissions/dc9e99c5-411c-4e17-9c14-8fc2b23d89e0

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_c3.hex_01.Thm_GroundTheory_Automorphic_Anisotropic_map_baseMap_mul
import Theorems.hex_a6.hex_31.Thm_GroundTheory_Automorphic_Anisotropic_cstar_baseMap
import Theorems.hex_7a.hex_2f.Thm_GroundTheory_Automorphic_Anisotropic_baseMatrix_baseMap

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
theorem _root_.solution (f : R →ₐ[K] R') (X : Matrix ι ι (R ⊗[K] E)) :
    (cstar X * baseMatrix K H R * X).map (baseMap f) =
      cstar (X.map (baseMap f)) * baseMatrix K H R' * X.map (baseMap f) := by
  rw [map_baseMap_mul, map_baseMap_mul, cstar_baseMap, baseMatrix_baseMap]
end GroundTheory.Automorphic.Anisotropic
