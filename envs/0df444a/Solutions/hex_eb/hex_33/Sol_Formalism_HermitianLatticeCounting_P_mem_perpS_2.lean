-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.mem_perpS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:51.063573+00:00
-- url     : https://prove2.me/submissions/e929d124-123d-41e5-9a20-2dbdfe1489e8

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
theorem solution (H : HermSpace K V) (S : Submodule K V) (v : V) :
    v ∈ perpS H S ↔ ∀ s ∈ S, H.B s v = 0 := by 
  exact Iff.rfl
