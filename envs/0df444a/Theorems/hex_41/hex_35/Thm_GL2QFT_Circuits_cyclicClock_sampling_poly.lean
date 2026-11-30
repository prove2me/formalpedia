-- Prove2me | Theorems.hex_41.hex_35.Thm_GL2QFT_Circuits_cyclicClock_sampling_poly
-- name    : GL2QFT.Circuits.cyclicClock_sampling_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:21:44.654214+00:00
-- url     : https://prove2.me/theorems/4135e343-0db8-5b6f-bf40-72bdc9aa01b9
-- title:
--   Dyadic phase estimation of modular translation, with a printed adjoint
-- statement:
--   Starting with $|a,F_x,0\rangle$, generate the finite-clock state whose amplitude at $j$ is the $2^t$-point Fourier estimate of $x/N$. Return all scratch to zero to within error $1/(4\cdot2^t)$ in the full Euclidean norm. Supply a polynomial-time printer for this circuit and its exact adjoint.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026, phase estimation; R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1.

import Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem GL2QFT.Circuits.cyclicClock_sampling_poly : ∃ f g : Layers, printed f ∧ printed g ∧
    ∀ w t N [NeZero N], N≤2^w →
      circUnitary (g w t N)=(circUnitary (f w t N))ᴴ ∧
      ∀ a x : ZMod N,‖act (circUnitary (f w t N)) (eigen w t N a x 0)-measured w t N a x‖≤1/(4*(order t:ℝ)) := by sorry
