-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.B_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:48:08.09887+00:00
-- url     : https://prove2.me/submissions/8dcdb3c1-3529-4752-8fc0-80a5c67f103c

import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S6
open scoped BigOperators
open Matrix
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
variable {K : Type} [Field K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ}
theorem solution (H : HermSpace K V) {n : ℕ} (c : Fin n → K) (u : Fin n → V) (y : V) :
    H.B (∑ a, c a • u a) y = ∑ a, c a * H.B (u a) y := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
