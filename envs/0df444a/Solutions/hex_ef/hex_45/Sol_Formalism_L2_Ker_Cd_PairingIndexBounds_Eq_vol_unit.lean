-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.vol_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:40.322426+00:00
-- url     : https://prove2.me/submissions/4f3f4674-1378-4b91-b901-a24325cea539

import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_3b.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_28.hex_3a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_6f.hex_7f.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_a0.hex_6a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_vol_mul_cS_le_one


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution {N : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} (hL : SD D L) :
    DN.vol D L * CU.cS D (DN.vol D L) = 1 := by
  exact le_antisymm (DN.vol_mul_cS_le_one D L (DN.sd_int D hL)) (DN.unitDisc D N L hL)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
