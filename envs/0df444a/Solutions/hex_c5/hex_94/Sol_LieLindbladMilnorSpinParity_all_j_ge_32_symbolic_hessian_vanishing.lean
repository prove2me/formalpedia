-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.all_j_ge_32_symbolic_hessian_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:12:47.990809+00:00
-- url     : https://prove2.me/submissions/03b41428-4b72-4eaf-a62e-892f16188ea8

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (n : Int) (hn : 3 ≤ n) :
    (comm1 (O1 n) applyX0 v0 = vZero ∧
     comm1 (O2 n) applyX0 v0 = vZero ∧
     comm1 (O3 n) applyX0 v0 = vZero) ∧
    (firstDerivO1 (O1 n) = ⟨-4, 0, 0, 0, 0⟩ ∧
     firstDerivO1 (O2 n) = ⟨4, 0, 0, 0, 0⟩ ∧
     firstDerivO1 (O3 n) = vZero) ∧
    (symHessO1 (O1 n) (O1 n) = vZero ∧
     symHessO1 (O1 n) (O2 n) = vZero ∧
     symHessO1 (O1 n) (O3 n) = vZero ∧
     symHessO1 (O2 n) (O2 n) = vZero ∧
     symHessO1 (O2 n) (O3 n) = vZero ∧
     symHessO1 (O3 n) (O3 n) = vZero) ∧
    (0 < 24 * (n - 2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩ <;>
    simp [vZero, firstDerivO1, symHessO1, comm2, comm1, vAdd, vSub, O1, O2, O3,
          ladderJp, ladderJm, ladderTwoJ3, applyX0, applyX1, v0, v1] <;>
    grind
