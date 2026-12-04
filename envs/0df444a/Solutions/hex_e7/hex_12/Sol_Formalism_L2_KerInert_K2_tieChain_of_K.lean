-- Prove2me | solution 1 for Formalism.L2.KerInert.K2.tieChain_of_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:23:52.50504+00:00
-- url     : https://prove2.me/submissions/a6e0793d-d37b-447c-8c2c-f38bcccf5aec

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.L2.KerInert.K2
theorem _root_.solution {Y : Pend X} (R : RecSide X Y) (hC : TieChainK R) (hR : TieRat R) : TieChain R :=
  fun j hj x => hC j hj x (R.KL j x) (hR j hj x)
end Formalism.L2.KerInert.K2
