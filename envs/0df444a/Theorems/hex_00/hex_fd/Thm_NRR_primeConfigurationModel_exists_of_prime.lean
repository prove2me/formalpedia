-- Prove2me | Theorems.hex_00.hex_fd.Thm_NRR_primeConfigurationModel_exists_of_prime
-- name    : NRR.primeConfigurationModel_exists_of_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:51.388381+00:00
-- url     : https://prove2.me/theorems/00fd233f-6ca0-5a43-bf84-c45453b17c58
-- title:
--   NRR: prime Configuration Model exists of prime
-- statement:
--   Public existence statement for the concrete compact model.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Phase5Complete.lean#L49-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Phase5Complete.lean#L49-L53

import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_84.hex_28.Def_NRR_PrimePolyhedron_FoxNeuwirth_Phase5Complete
set_option autoImplicit true
open NRR
variable {p : ℕ}
attribute [instance]
  FoxNeuwirthPhase5Data.topCellFintype
  FoxNeuwirthPhase5Data.topCellDecidableEq

theorem NRR.primeConfigurationModel_exists_of_prime
    (hp : Nat.Prime p) :
    ∃ M : PrimeConfigurationModel hp,
      M = foxNeuwirthTopCellModel hp := by sorry
