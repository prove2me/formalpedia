-- Prove2me | solution 1 for Formalism.L2.Col.topNeighbour_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:37:41.684701+00:00
-- url     : https://prove2.me/submissions/07b6dbc4-6b72-43c5-bcb2-3abf4bdaa015

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_b1.hex_d7.Thm_Formalism_L2_Col_card_topNeighbours_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ Q ≠ Q) (hST : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q)
    (hSG : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) (g : DecoSet E n ST SG) : decoratedNeighbourAtPrime Q g ∈ g.heckeSet Q.asIdeal n := by
  have hc := card_topNeighbours_eq_one Q hne hST hSG g
  have hn : (g.heckeSet Q.asIdeal n).Nonempty :=
    Set.nonempty_coe_sort.mp (Nat.card_eq_one_iff_unique.mp hc).2
  unfold decoratedNeighbourAtPrime
  rw [dif_pos hn]
  exact hn.some_mem
end Formalism.L2.Col
