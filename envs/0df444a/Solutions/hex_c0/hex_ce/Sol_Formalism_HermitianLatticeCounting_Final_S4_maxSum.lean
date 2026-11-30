-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.maxSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:59:11.199796+00:00
-- url     : https://prove2.me/submissions/6e3bc355-e122-4bbb-a775-378930ecaa86

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_c0.hex_58.Thm_Formalism_HermitianLatticeCounting_P_S4aux_maximal_sum_bound
import Theorems.hex_a4.hex_1c.Thm_Formalism_HermitianLatticeCounting_P_maximal_sum_bound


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.MaxSum := Formalism.HermitianLatticeCounting.P.maximal_sum_bound
end Formalism.HermitianLatticeCounting.Final.S4
