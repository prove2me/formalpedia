-- Prove2me | solution 1 for PI.StabPairs.Conv.N3gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:28:39.041053+00:00
-- url     : https://prove2.me/submissions/7dd1dbec-cd5c-4ca9-836a-cd1581df4f7f

import Definitions.hex_5b.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_IsUnitDetOfMemGV
import Definitions.hex_8e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_UtSubOneLast
import Definitions.hex_48.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_HermBvecFvec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabPairs PI.StabPairs.Conv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2 PI.StabPairsW
namespace PI.StabPairs.Conv
theorem _root_.solution (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (M : B.Mat k r) (i j : Fin (2 * r + k + 1))
    (hi : r ≤ i.val) (x : Fin (r + 1) → ℂ) (hx : x (Fin.last r) = 0)
    (h : M *ᵥ bvec j = bvec j + Ff k r z *ᵥ x) : M i j = if i = j then 1 else 0 := by
  classical
  have h1 := congrFun h i
  have hMj : (M *ᵥ bvec j) i = M i j := by
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hMj] at h1
  rw [h1, Pi.add_apply]
  have h2 : (Ff k r z *ᵥ x) i = 0 := by
    simp only [Matrix.mulVec, dotProduct, Ff, Matrix.of_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.val < r
    · have : fvec k r z b i = 0 := by
        unfold fvec
        rw [dif_pos hb]
        exact Pi.single_eq_of_ne (fun h' => by
          have := congrArg Fin.val h'
          simp [eI] at this
          omega) _
      rw [this, zero_mul]
    · have hbl : b = Fin.last r := Fin.ext (by have := b.isLt; simp; omega)
      rw [hbl, hx, mul_zero]
  rw [h2, add_zero]
  simp [bvec, Pi.single_apply]
end PI.StabPairs.Conv
