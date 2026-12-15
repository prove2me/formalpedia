-- Prove2me | Theorems.hex_3a.hex_a2.Thm_InteractionPictureSim_eq_18
-- name    : InteractionPictureSim.eq_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:31.68115+00:00
-- url     : https://prove2.me/theorems/3aa2e8bd-42d2-58f4-9627-56c3943ee7da
-- title:
--   Eq. (18) — interaction-picture identity $e^{-iAt}\,\mathcal T e^{-i\int_0^tH_I(s)ds}=e^{-i(A+B)t}$
-- statement:
--   Let $A,B\in\mathbb C^{N\times N}$ be Hermitian and time-independent, $t>0$, $H_I(s)=e^{iAs}Be^{-iAs}$, and let $U_I$ be the time-ordered exponential $\mathcal T e^{-i\int_0^sH_I(r)dr}$ on $[0,t]$ ($U_I(0)=I$, $U_I'=-iH_IU_I$). Then
--   $$e^{-iAt}\,\mathcal T\bigl[e^{-i\int_0^tH_I(s)ds}\bigr]=e^{-i(A+B)t},$$
--   so for every initial state $|\psi(0)\rangle$, $e^{-iAt}\mathcal T[e^{-i\int_0^tH_I}]|\psi(0)\rangle=e^{-i(A+B)t}|\psi(0)\rangle$.
--
--   Differences from the source:
--   - encoding: the state identity |ψ(t)⟩ = e^{−iAt}T[e^{−i∫H_I}]|ψ(0)⟩ = e^{−i(A+B)t}|ψ(0)⟩ for every initial state → the operator identity exp(−itA) · U_I t = exp(−it(A + B)); reason: two matrices agree on every vector iff they are equal
--   - reading: T[e^{−i∫_0^t H_I(s)ds}], the interaction-picture propagator (p. 7) → U_I t for any U_I with IsPropagatorOn (interactionHam A B) t U_I; reason: Eq. (5) defines T e^{…} as the time-evolution operator of the Schrödinger equation; for H continuous on [0, t] the linear ODE has exactly one solution on [0, t], so quantifying over it is the same operator
--   - encoding: A, B Hermitian (Hamiltonian H = A + B) on the system's Hilbert space → A B : Matrix (Fin N) (Fin N) ℂ with A.IsHermitian, B.IsHermitian; reason: finite-dimensional Hilbert space ℂ^N, as everywhere in the paper
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, Interaction-picture identity, Eq. (18) (Section IV, p. 7)

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
import Definitions.hex_83.hex_6a.Def_InteractionPictureSim_InteractionHam

open scoped Matrix.Norms.L2Operator

namespace InteractionPictureSim

/-- **Eq. (18)** (Section IV, p. 7). Let `A, B ∈ ℂ^{N×N}` be Hermitian (time-independent), `t > 0`,
`H_I(s) = e^{iAs} B e^{−iAs}`, and let `U_I` be the time-ordered exponential
`T e^{−i∫_0^s H_I(r) dr}` on `[0, t]` (`U_I 0 = 1`, `U_I' = −i H_I U_I`). Then
`e^{−iAt} U_I(t) = e^{−i(A+B)t}`: evolving any initial state `|ψ(0)⟩` in the interaction picture
and rotating back gives the Schrödinger-picture state `e^{−i(A+B)t}|ψ(0)⟩`. -/
theorem eq_18 {N : ℕ} (A B : Mat N) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ)
    (ht : 0 < t) (UI : ℝ → Mat N) (hUI : IsPropagatorOn (interactionHam A B) t UI) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) * UI t =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • (A + B)) := by sorry

end InteractionPictureSim
