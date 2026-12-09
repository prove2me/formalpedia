-- Prove2me | solution 1 for Formalism.L2.Col.finiteness_bounded_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:34.810496+00:00
-- url     : https://prove2.me/submissions/6a95e908-dd6b-4a55-bc5d-f53b86f48fd5

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_3f.hex_f6.Thm_Formalism_L2_Col_twFin_bdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (sharp : Bool) : TwFinQ X Pr R sharp := fun _ _ hP hd => twFin_bdd sharp hP hd
end Formalism.L2.Col
