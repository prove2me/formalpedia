-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.toConfig_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:04.85805+00:00
-- url     : https://prove2.me/submissions/3d8e65f4-aac2-4fcf-adf3-77e8299d543d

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
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.toConfig (g • x) = g • M.toConfig x :=
  M.toConfig_equivariant g x
end NRR.PrimeConfigurationModel
