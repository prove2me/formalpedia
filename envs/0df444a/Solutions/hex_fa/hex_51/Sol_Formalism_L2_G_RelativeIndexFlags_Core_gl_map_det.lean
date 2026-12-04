-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.gl_map_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:32.452258+00:00
-- url     : https://prove2.me/submissions/24145524-9a66-43c9-9c75-9d7141e0cce9

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {k : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : GL (Fin k) R) :
    IsUnit ((A : Matrix (Fin k) (Fin k) R).map φ).det := by
  have h1 : ((A : Matrix (Fin k) (Fin k) R).map φ).det = φ (A : Matrix (Fin k) (Fin k) R).det :=
    (RingHom.map_det φ _).symm
  rw [h1]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).map φ
end Formalism.L2.G.RelativeIndexFlags.Core
