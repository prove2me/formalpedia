-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.quad_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:36.923932+00:00
-- url     : https://prove2.me/submissions/1de740b5-c45d-46ba-bdcc-d3a8f12507c3

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_8e.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBL_swap3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {α N : Type} [Fintype N] (Y : Finset α) (A : N → α → α → ℂ) (θ : N → ℝ) (M : ℂ) (c d : α → ℂ) :
    ∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * (M * ∑ n, (θ n : ℂ) * A n p q) =
      M * ∑ n, (θ n : ℂ) * ∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * A n p q := by
  have e : ∀ p q, c p * conj (d q) * (M * ∑ n, (θ n : ℂ) * A n p q) =
      ∑ n, M * ((θ n : ℂ) * (c p * conj (d q) * A n p q)) := by
    intro p q
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [e]
  rw [swap3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
end Formalism.FourierDecayAlt.P.PBL
