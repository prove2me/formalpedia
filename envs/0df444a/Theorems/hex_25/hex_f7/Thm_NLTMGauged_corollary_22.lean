-- Prove2me | Theorems.hex_25.hex_f7.Thm_NLTMGauged_corollary_22
-- name    : NLTMGauged.corollary_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:20.159586+00:00
-- url     : https://prove2.me/theorems/25f76402-553e-5ab9-9567-fac12645223a
-- title:
--   Corollary 22 — leakage bound ‖P(I − 1_[0,e](H′))P‖ ≤ E*/(e+1), and ≤ ⟨S₀|H′|S₀⟩/(e+1) for the completed stabilizer projectors
-- statement:
--   (1) Suppose $H'\ge0$ has integer spectrum and $P\ne0$ is an orthogonal projector satisfying $PH'P=E_*P$. For an integer $e\ge0$ let $Q'_e:=1_{[0,e]}(H')$. Then $\|P(I-Q'_e)P\|_\infty\le E_*/(e+1)$. (2) Under these spectral assumptions, the projectors of Lemma 6 and Corollary 21 have leakage at most $\langle S_0|H'|S_0\rangle/(e+1)$: on a qudit system, for a stabilizer state $|S_0\rangle$ and any such $P$ with $PH'P=E_*P$ and $E_*\le\langle S_0|H'|S_0\rangle$, $\|P(I-Q'_e)P\|_\infty\le\langle S_0|H'|S_0\rangle/(e+1)$.
--
--   Differences from the source:
--   - encoding: integer spectrum → every eigenvalue of H′ is an integer; reason: same condition
--   - generalization: the projectors in Lemma 6 and Corollary 21 → any orthogonal projector P ≠ 0 on a qudit system with P H′ P = E* P and E* ≤ ⟨S₀|H′|S₀⟩ for a stabilizer state |S₀⟩ (the other properties of those projectors are not assumed); reason: the clause only uses these two properties; the projectors of Lemma 6 and of Corollary 21 (qubits, d_v = 2) have them, so both are special cases
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Corollary 22, p. 33

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix
open scoped ComplexOrder

namespace NLTMGauged

/-- **Corollary 22** (leakage bound, arXiv:2609.40220v1, p. 33). (1) If `H' ≥ 0` has integer
spectrum and `P ≠ 0` is an orthogonal projector with `P H' P = E_* P`, then for every integer
`e ≥ 0`, `‖P(I − Q'_e)P‖_∞ ≤ E_*/(e + 1)` with `Q'_e := 1_{[0,e]}(H')`. (2) Under these spectral
assumptions, the projectors of Lemma 6 and Corollary 21 (on a qudit system, with
`P H' P = E_* P` and `E_* ≤ ⟨S_0|H'|S_0⟩` for a stabilizer state `|S_0⟩`) have leakage
`‖P(I − Q'_e)P‖_∞ ≤ ⟨S_0|H'|S_0⟩/(e + 1)`. -/
theorem corollary_22 :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H P : Matrix ι ι ℂ) (E : ℝ) (e : ℕ),
      H.PosSemidef → (∀ (μ : ℂ) (φ : ι → ℂ), φ ≠ 0 → H *ᵥ φ = μ • φ → ∃ z : ℤ, μ = z) →
      IsOrthProj P → P ≠ 0 → P * H * P = (E : ℂ) • P →
      opNorm (P * (1 - specProj H (Set.Icc 0 e)) * P) ≤ E / (e + 1)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ) (H P : Op d) (E : ℝ)
      (ψ₀ : Config d → ℂ) (e : ℕ), IsStabilizerState ψ₀ →
      H.PosSemidef → (∀ (μ : ℂ) (φ : Config d → ℂ), φ ≠ 0 → H *ᵥ φ = μ • φ → ∃ z : ℤ, μ = z) →
      IsOrthProj P → P ≠ 0 → P * H * P = (E : ℂ) • P → E ≤ expect H ψ₀ →
      opNorm (P * (1 - specProj H (Set.Icc 0 e)) * P) ≤ expect H ψ₀ / (e + 1)) := by sorry

end NLTMGauged
