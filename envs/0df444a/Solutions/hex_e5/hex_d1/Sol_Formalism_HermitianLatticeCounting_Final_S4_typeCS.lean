-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.typeCS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:00:23.755877+00:00
-- url     : https://prove2.me/submissions/508308b0-2ca4-47f2-aaf4-29657f0c3b29

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_c5.hex_a2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_type_cauchy_schwarz
import Theorems.hex_d2.hex_2e.Thm_Formalism_HermitianLatticeCounting_P_type_cauchy_schwarz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.S4
namespace Formalism.HermitianLatticeCounting.Final.S4
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.TypeCS := Formalism.HermitianLatticeCounting.P.type_cauchy_schwarz
end Formalism.HermitianLatticeCounting.Final.S4
