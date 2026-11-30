-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.isClosed_referenceZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:32.947233+00:00
-- url     : https://prove2.me/submissions/7e467406-c7b6-4726-b73e-8bd4156148e9

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model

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
    IsClosed M.referenceZeroSet :=
  isClosed_eq M.reference.continuous continuous_const
end NRR.PrimeConfigurationModel
