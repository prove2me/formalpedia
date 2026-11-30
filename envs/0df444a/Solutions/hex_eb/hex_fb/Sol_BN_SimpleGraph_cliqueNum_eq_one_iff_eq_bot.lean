-- Prove2me | solution 1 for BN.SimpleGraph.cliqueNum_eq_one_iff_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:33.627644+00:00
-- url     : https://prove2.me/submissions/1ac8c84e-f8ad-4d32-a51a-160ae2a85bf0

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Theorems.hex_da.hex_22.Thm_BN_SimpleGraph_one_le_cliqueNum
import Theorems.hex_e1.hex_46.Thm_BN_SimpleGraph_eq_bot_of_cliqueNum_eq_one

set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]
namespace BN.SimpleGraph
theorem _root_.solution (G : SimpleGraph V) [Nonempty V] :
    G.cliqueNum = 1 ↔ G = ⊥ := by
  classical
  constructor
  · exact eq_bot_of_cliqueNum_eq_one G
  · rintro rfl
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (⊥ : SimpleGraph V).exists_isNClique_cliqueNum
      have hsub := hs.isClique.subsingleton
      have hcard : s.card ≤ 1 :=
        Finset.card_le_one_iff_subsingleton.mpr hsub
      rwa [hs.card_eq] at hcard
    · exact one_le_cliqueNum (⊥ : SimpleGraph V)
end BN.SimpleGraph
