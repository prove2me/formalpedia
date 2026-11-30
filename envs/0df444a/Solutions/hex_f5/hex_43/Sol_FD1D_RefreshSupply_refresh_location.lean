-- Prove2me | solution 1 for FD1D.RefreshSupply.refresh_location
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:05:52.599936+00:00
-- url     : https://prove2.me/submissions/dc06896c-330d-4eab-bf10-3c9444122b56

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply
namespace FD1D.RefreshSupply
theorem _root_.solution {L m : ℕ}
    (initial replenishment : RefreshSupply L m) (k : ℕ) (j : Fin m) :
    (initial.refresh replenishment k).location j =
      refreshAssignment initial.location replenishment.location k j :=
  rfl
end FD1D.RefreshSupply
