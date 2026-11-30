-- Prove2me | solution 1 for BN.SimpleGraph.eq_bot_of_cliqueNum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:36:42.169612+00:00
-- url     : https://prove2.me/submissions/3370e434-cb86-4640-bc0b-b24e3b600d64

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Theorems.hex_31.hex_fc.Thm_BN_SimpleGraph_two_le_cliqueNum_of_adj

set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]
namespace BN.SimpleGraph
theorem _root_.solution (G : SimpleGraph V) [Nonempty V]
    (hω : G.cliqueNum = 1) :
    G = ⊥ := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro u v huv
  have htwo := two_le_cliqueNum_of_adj G huv
  omega
end BN.SimpleGraph
