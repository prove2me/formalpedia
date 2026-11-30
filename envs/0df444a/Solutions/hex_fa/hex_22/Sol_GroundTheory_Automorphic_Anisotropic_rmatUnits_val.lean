-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.rmatUnits_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:00.877243+00:00
-- url     : https://prove2.me/submissions/450d4e51-856a-4cdf-8c9a-51c0a0a764b4

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision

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
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (R : Type*) [CommRing R] [Algebra K R] (x : (R ⊗[K] D)ˣ) :
    (rmatUnits b R x : Matrix (Fin d) (Fin d) R) = rmat b R x := rfl
end GroundTheory.Automorphic.Anisotropic
