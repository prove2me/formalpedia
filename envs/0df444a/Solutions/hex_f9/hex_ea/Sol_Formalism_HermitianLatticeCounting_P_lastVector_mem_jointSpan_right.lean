-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.lastVector_mem_jointSpan_right
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:10:09.250857+00:00
-- url     : https://prove2.me/submissions/38a87592-1adf-44d8-a22f-63f13465f12a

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
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution (F F' : FlagD H r) : F'.z ∈ V0 F F' := by
  unfold Formalism.HermitianLatticeCounting.S6.V0
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
end Formalism.HermitianLatticeCounting.P
