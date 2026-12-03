-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_comp_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:32.641312+00:00
-- url     : https://prove2.me/submissions/fecc2b49-e4ac-4d51-a00f-b77921724773

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_28.hex_8b.Thm_GroundTheory_Automorphic_Spherical_evalAt_permAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {p : LaurentRing n} (hp : p ∈ symmetricLaurent n) (z : Fin n → ℂˣ)
    (σ : Equiv.Perm (Fin n)) : evalAt (z ∘ σ) p = evalAt z p := by
  rw [← evalAt_permAct, hp σ]
end GroundTheory.Automorphic.Spherical
