-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.mulVec_mem_latK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:35:08.873687+00:00
-- url     : https://prove2.me/submissions/821d3e34-60ef-4a59-9aae-7223d172abd5

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution {g : GL (Fin n) L} (hg : Integ g) {k : ℕ} {x : Fin n → L} (hx : x ∈ latK L n k) :
    (g : Matrix (Fin n) (Fin n) L).mulVec x ∈ latK L n k := by
  have hx1 : ∀ j, Valued.v (x j) ≤ 1 := fun j => by
    have := hx j
    split_ifs at this
    · exact this
    · exact this.le
  intro i
  have e : ((g : Matrix (Fin n) (Fin n) L).mulVec x) i = ∑ j, (g : Matrix (Fin n) (Fin n) L) i j * x j := rfl
  rw [e]
  split_ifs with hi
  · refine Valuation.map_sum_le (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) fun j _ => ?_
    rw [map_mul]
    exact mul_le_one' (hg.1 i j) (hx1 j)
  · refine Valuation.map_sum_lt (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) one_ne_zero fun j _ => ?_
    rw [map_mul]
    by_cases hj : j.val < k
    · have hji : j < i := by
        rw [Fin.lt_def]; omega
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hx1 j)) (hg.2 i j hji)
    · have := hx j
      rw [if_neg hj] at this
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg.1 i j)) this
end GlobalTheory.CompanionTheory.DomGLVal
