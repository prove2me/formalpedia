-- Prove2me | Theorems.hex_29.hex_9b.Thm_BrickworkShadows_proposition_9
-- name    : BrickworkShadows.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:20.615284+00:00
-- url     : https://prove2.me/theorems/299bf0eb-415f-56ed-8438-96767150e773
-- title:
--   Proposition 9 — periodic BW shadows: second moment $=1/(v|S|v)$ for every state, so $\sigma^2_{BW}(v,\rho)\le1/(v|S|v)$ (corrected: the second moment, not the variance, is state independent)
-- statement:
--   Estimate $W(v)$ with brickwork shadows with periodic boundary conditions on $n=2M$ qubits, the bricks being independent and drawn from a unitary 3-design $\nu$ on $U(4)$ (Haar, or the two-qubit Clifford group). For every state $\rho$: $s=(v|S|v)>0$; the second moment of the estimator $f(i,U)=(W(v)|E_{i,U})/(v|S|v)$ is $\sum_i\mathbb E_Uf(i,U)^2(E_{i,U}|\rho)=1/(v|S|v)$, independently of $\rho$; and the variance $\sigma^2_{BW}(v,\rho)$ is a real number with $\sigma^2_{BW}(v,\rho)\le1/(v|S|v)$ (Eq. (67)).
--
--   Differences from the source:
--   - correction: "the variance of the estimator depends only on v" → the second moment equals 1/(v|S|v) for every state ρ (state independent); the variance σ²_BW(v,ρ) = 1/(v|S|v) − Tr(W(v)ρ)² ≤ 1/(v|S|v); reason: the variance depends on ρ through Tr(W(v)ρ)²: for v ≠ 0 the maximally mixed state gives 1/(v|S|v), an eigenstate of W(v) gives 1/(v|S|v) − 1; the proof (68)-(72) drops the first-moment term and shows the ρ-independence of the second moment, and Sec. 4 declares variances "up to first-moment terms" (DISPROOF.md)
--   - generalization: bricks Haar random (Sec. 3) and, in App. C, Clifford bricks via the 3-design property → bricks i.i.d. from any probability measure ν on U(4) with IsUnitaryDesign 3 ν; reason: the Haar measure is a 3-design (ν = haarU4 gives the paper's BW shadows); the uniform two-qubit Clifford group modulo phase, as a measure on representatives, is a 3-design [24, 25], which is the App. C case; the proof only uses third moments of each brick
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: (v|S|v), the second moment and the variance as real numbers → ∃ s : ℝ, 0 < s ∧ bwFrameElem = s ∧ secondMoment = 1/s ∧ ∃ t : ℝ, varianceBW = t ∧ t ≤ 1/s; n = 2M with [NeZero M]; reason: the Lean values are complex; the statement asserts they are the real numbers of the paper; positivity of s is a conclusion, so no x/0 default carries the statement
-- source:
--   arXiv:2211.09835v2, Proposition 9, p. 23

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_ea.hex_22.Def_BrickworkShadows_Design

open MeasureTheory

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Proposition 9, p. 23 (corrected: the second moment, not the variance, is
independent of the state). Estimate `W(v)` with brickwork shadows with periodic boundary conditions
on `n = 2M` qubits, the bricks being independent and drawn from a unitary 3-design `ν` on `U(4)` (the
Haar measure, or the two-qubit Clifford group). For every state `ρ`, the frame element
`s = (v|S|v)` is positive, the second moment of the estimator `f(i,U) = (W(v)|E_{i,U})/(v|S|v)` is
`Σ_i E_U f(i,U)²(E_{i,U}|ρ) = 1/(v|S|v)`, independently of `ρ`, and the variance
`σ²_BW(v, ρ) = 1/(v|S|v) − Tr(W(v)ρ)²` satisfies `σ²_BW(v, ρ) ≤ 1/(v|S|v)` (Eq. (67)). -/
theorem proposition_9 (M : ℕ) [NeZero M] (ν : Measure U4) [IsProbabilityMeasure ν]
    (hν : IsUnitaryDesign 3 ν) (v : PauliLabel (2 * M)) (ρ : Op (2 * M)) (hρ : IsDensity ρ) :
    ∃ s : ℝ, 0 < s ∧ bwFrameElem ν .periodic M v v = s ∧
      secondMoment ν .periodic M v ρ = ((1 / s : ℝ) : ℂ) ∧
      ∃ t : ℝ, varianceBW ν .periodic M v ρ = t ∧ t ≤ 1 / s := by sorry

end BrickworkShadows
