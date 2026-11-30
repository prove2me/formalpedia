-- Prove2me | solution 1 for NRR.PrimeSymmetry.config_smul_eq_self_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:51.105751+00:00
-- url     : https://prove2.me/submissions/bcb69354-6942-4501-848d-849a4016135f

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Theorems.hex_64.hex_5b.Thm_NRR_Config_relabel_eq_self_imp
import Theorems.hex_58.hex_c9.Thm_NRR_PrimeSymmetry_toPerm_injective


set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry
namespace NRR.PrimeSymmetry
theorem _root_.solution
    (g : PrimeSymmetry hp) (s : Config p) (h : g • s = s) :
    g = 1 := by
  apply PrimeSymmetry.toPerm_injective hp
  exact Config.relabel_eq_self_imp (PrimeSymmetry.toPerm hp g) s h
end NRR.PrimeSymmetry
