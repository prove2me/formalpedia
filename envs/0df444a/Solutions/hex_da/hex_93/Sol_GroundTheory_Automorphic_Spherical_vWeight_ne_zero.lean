-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.vWeight_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:48:52.315816+00:00
-- url     : https://prove2.me/submissions/132a4951-c331-4d51-a5a5-55fb79c27b64

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_6a.hex_56.Thm_GroundTheory_Automorphic_Spherical_vPoly_ne_zero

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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {t : ℂ} (ht : Function.Injective fun k : ℕ => t ^ k) (l : Fin n → ℤ) :
    vWeight t l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => vPoly_ne_zero ht _
end GroundTheory.Automorphic.Spherical
