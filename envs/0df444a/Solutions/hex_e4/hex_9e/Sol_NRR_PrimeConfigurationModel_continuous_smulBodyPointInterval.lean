-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.continuous_smulBodyPointInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:40:20.503373+00:00
-- url     : https://prove2.me/submissions/fb140a06-f507-45b5-b335-2e26a1318aa7

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Theorems.hex_4a.hex_84.Thm_NRR_Config_continuous_smul
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp) (g : PrimeSymmetry hp) :
    Continuous (M.smulBodyPointInterval (K := K) (A := A) g) :=
  ((continuous_fst.comp continuous_fst).prodMk
      ((M.continuous_smul g).comp (continuous_snd.comp continuous_fst))).prodMk
    continuous_snd
end NRR.PrimeConfigurationModel
