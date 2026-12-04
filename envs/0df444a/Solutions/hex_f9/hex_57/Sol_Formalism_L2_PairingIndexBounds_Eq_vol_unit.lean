-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.vol_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:43:57.222174+00:00
-- url     : https://prove2.me/submissions/3494e71f-5ea7-40c5-8068-7bb69c6a80c1

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_3b.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {N : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} (hL : SD D L) :
    DN.vol D L * CU.cS D (DN.vol D L) = 1 :=
  le_antisymm (DN.vol_mul_cS_le_one (D := D) L (DN.sd_int (D := D) hL)) (DN.unitDisc (D := D) N L hL)
end Formalism.L2.PairingIndexBounds.Eq
