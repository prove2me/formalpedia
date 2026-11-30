-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.referenceZeroSet_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:17.040069+00:00
-- url     : https://prove2.me/submissions/9aedc151-ccff-4759-8c5f-c9145950026b

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Theorems.hex_e0.hex_fa.Thm_NRR_IsPrimeEquivariant_zeroSet_invariant


set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction
namespace NRR.PrimeConfigurationModel
theorem _root_.solution (M : PrimeConfigurationModel hp) :
    IsPrimeInvariant (hp := hp) M.referenceZeroSet :=
  M.reference_equivariant.zeroSet_invariant (fun g =>
    PrimeSymmetry.zeroSumSMulZero.smul_zero g)
end NRR.PrimeConfigurationModel
