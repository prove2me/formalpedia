-- Prove2me | solution 1 for Formalism.L2.Col.topNeighbour_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:15.540007+00:00
-- url     : https://prove2.me/submissions/3e3e7e86-1ba5-4d9c-a3da-daaac5ef36d5

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_b1.hex_d7.Thm_Formalism_L2_Col_card_topNeighbours_eq_one
import Theorems.hex_df.hex_3e.Thm_Formalism_L2_Col_topNeighbour_mem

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
    (hSG : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) {g z : DecoSet E n ST SG} (hz : z ∈ g.heckeSet Q.asIdeal n) :
    z = decoratedNeighbourAtPrime Q g := by
  have hc := card_topNeighbours_eq_one Q hne hST hSG g
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  have hm := topNeighbour_mem Q hne hST hSG g
  exact congrArg Subtype.val (@Subsingleton.elim _ hs ⟨z, hz⟩ ⟨_, hm⟩)
end Formalism.L2.Col
