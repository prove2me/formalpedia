-- Prove2me | solution 1 for SquareMaximality.Dual.spanningRestrict_mono_vertices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:20:28.464877+00:00
-- url     : https://prove2.me/submissions/97d54fb3-8925-4ebb-9655-68899a365696

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (hST : S ⊆ T) :
    spanningRestrict G S ≤ spanningRestrict G T := by
  intro u v huv
  exact ⟨huv.1, hST huv.2.1, hST huv.2.2⟩
end SquareMaximality.Dual
