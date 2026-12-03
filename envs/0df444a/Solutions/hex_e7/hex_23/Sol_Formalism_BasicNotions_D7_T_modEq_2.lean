-- Prove2me | solution 2 for Formalism.BasicNotions.D7.T_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:45.277557+00:00
-- url     : https://prove2.me/submissions/66a60ed5-1f99-4d61-9101-0beba42f580c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_27.hex_c6.Thm_Formalism_BasicNotions_D7_modT_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (u : D.what₂.Word) : (D.mem u).A.T ≡ 1 [MOD D.modT] :=
  ((Nat.modEq_iff_dvd).2 (by exact_mod_cast D.modT_dvd u)).symm
end Formalism.BasicNotions.D7
