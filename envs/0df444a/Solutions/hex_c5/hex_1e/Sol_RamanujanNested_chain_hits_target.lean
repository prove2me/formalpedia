-- Prove2me | solution 1 for RamanujanNested.chain_hits_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:15.825184+00:00
-- url     : https://prove2.me/submissions/c1c23b17-fb42-44cd-be72-07e3bb25edd3

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (N : ℕ) :
    chainClosedForm N 1 = (N : ℝ) := by
  unfold chainClosedForm
  push_cast
  ring
end RamanujanNested
