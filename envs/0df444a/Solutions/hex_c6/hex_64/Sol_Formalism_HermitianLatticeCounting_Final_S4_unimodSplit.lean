-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.unimodSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:00:48.371019+00:00
-- url     : https://prove2.me/submissions/4f6e4805-d88b-4b20-80e6-f93ab7e31f31

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_15.hex_b3.Thm_Formalism_HermitianLatticeCounting_P_S4aux_unimodular_split
import Theorems.hex_ff.hex_8d.Thm_Formalism_HermitianLatticeCounting_P_unimodular_split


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.UnimodSplit := Formalism.HermitianLatticeCounting.P.unimodular_split
end Formalism.HermitianLatticeCounting.Final.S4
