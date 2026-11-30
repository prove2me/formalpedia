-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:50:16.559928+00:00
-- url     : https://prove2.me/submissions/53f46486-6ea6-4fb9-b642-498f4d00e816

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
import Theorems.hex_d3.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
import Theorems.hex_df.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2
import Theorems.hex_b3.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
theorem _root_.solution {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {c : κ} {l : Ix κ → ℤ}
    (hsp : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)))
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) {Q : Ideal (MRing (FinTwoTypeFamily κ))} (hQ : Q.IsPrime)
    (hH : IsHorizontal Q) (hR : IsRelevant Q) :
    twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l} ≤ Q ↔
      twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c} ≤ Q := by
  obtain ⟨i₀, hi₀⟩ := hR 0
  obtain ⟨j₀, hj₀⟩ := hR 1
  obtain ⟨d, hd0, hd⟩ := den_rel (c := c) (l := l) hl
  constructor
  · intro h
    refine sup_le (le_sup_left.trans h) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rcases hQ.mem_or_mem (h (hd j₀)) with h1 | h1
    · rcases hQ.mem_or_mem h1 with h2 | h2
      · exact absurd h2 (intCast_not_mem hH hd0)
      · exact h2
    · exact absurd h1 hj₀
  · intro h
    refine sup_le (le_sup_left.trans h) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rcases hQ.mem_or_mem (h (num_rel hsp hl i₀)) with h1 | h1
    · exact absurd h1 hi₀
    · exact h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
