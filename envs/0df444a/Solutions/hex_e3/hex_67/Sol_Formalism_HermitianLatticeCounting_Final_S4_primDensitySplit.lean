-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.primDensitySplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:01:51.959078+00:00
-- url     : https://prove2.me/submissions/45901a70-17d7-4f79-a875-a5a2393b6567

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_b3.hex_ae.Thm_Formalism_HermitianLatticeCounting_P_S4aux_primitive_density_split
import Theorems.hex_f0.hex_5c.Thm_Formalism_HermitianLatticeCounting_P_primitive_density_split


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.PrimDensitySplit := Formalism.HermitianLatticeCounting.P.primitive_density_split
end Formalism.HermitianLatticeCounting.Final.S4
