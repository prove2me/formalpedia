-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.diagGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:15:17.839722+00:00
-- url     : https://prove2.me/submissions/d868862b-7db1-45a8-a039-406ab94745c4

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
local notation "𝒩" => Fintype.card (ι × κ)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}
variable (R)
variable {R}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (f : R →ₐ[K] R') (g : GL ι (R ⊗[K] E)) :
    (diagGL f g : Matrix ι ι (R' ⊗[K] E)) = (g : Matrix ι ι (R ⊗[K] E)).map (baseMap f) := rfl
end GroundTheory.Automorphic.Anisotropic
