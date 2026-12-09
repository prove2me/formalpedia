-- Prove2me | Theorems.hex_37.hex_e3.Thm_DupuisDecoupling_Broadcast_theorem_5_4
-- name    : DupuisDecoupling.Broadcast.theorem_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:35.689351+00:00
-- url     : https://prove2.me/theorems/37e372f1-6a4d-5401-b872-91442282b302
-- title:
--   Theorem 5.4 — capacity region = convex hull of the multi-letter regions (5.14) (corrected: Q₂ − E₂)
-- statement:
--   Let $\mathcal N^{A'\to C_1C_2}$ be a quantum broadcast channel with Stinespring extension $U_{\mathcal N}$. The capacity region for rate-limited quantum transmission of $\mathcal N$ (the set of achievable four-tuples $(Q_1,Q_2,E_1,E_2)$) equals the convex hull of the union, over all $n\ge1$ and all pure states $|\varphi\rangle^{A_1A_2A'^nD}$ (on any finite-dimensional $A_1,A_2,D$), of the nonnegative rate points satisfying
--   $$Q_1+E_1\le\tfrac1nH(A_1)_\psi,\quad Q_1-E_1\le\tfrac1nI(A_1\rangle C_1^n)_\psi,\quad Q_2+E_2\le\tfrac1nH(A_2)_\psi,\quad Q_2-E_2\le\tfrac1nI(A_2\rangle C_2^n)_\psi,\quad Q_1+Q_2+E_1+E_2\le\tfrac1nH(A_1A_2)_\psi\qquad(5.14)$$
--   for $|\psi\rangle^{A_1A_2C_1^nC_2^nDE^n}=U_{\mathcal N}^{\otimes n}|\varphi\rangle^{A_1A_2A'^nD}$.
--
--   **Formalization Note** The hull is the plain convex hull, as printed (no closure); see the moderation notes for the closure question.
--
--   Differences from the source:
--   - encoding: complex finite-dimensional Hilbert spaces A, B, … (p. 6), pure states |ψ⟩, operators in L(A) → finite types with their computational bases; pure states as unit vectors of EuclideanSpace ℂ over the product of the system types; operators as complex matrices; tensor factors listed in a fixed (regrouped) order; reason: every finite-dimensional Hilbert space is isometric to ℂ^d; the trace norm and the entropies are invariant under the regrouping of tensor factors; same instances
--   - encoding: H(A)_ρ, H(A|B)_ρ, I(A;B)_ρ, I(A⟩B)_ρ with log base 2 (Defs 2.4–2.8, p. ix) → published QAlgorithms.vnEntropy (bits) and the local condEntropy, mutualInfo, coherentInfo built on it, evaluated on the reduced states (partial traces) of the pure state; reason: literal definitions; same values
--   - reading: encoders E_n^{M_{1,n}Ã_{1,n}→A′ⁿ} and decoders D_{i,n}^{C_iⁿB_{i,n}→M_{i,n}} of the achievability definition (p. 72) → BroadcastCode: a CPTP encoder on M₁Ã₁M₂Ã₂ → A′ⁿ and CPTP decoders C_iⁿB_i → M_i, with |M_i| = |R_i| = m_i ≥ 1 and |Ã_i| = |B_i| = e_i ≥ 1; reason: the printed superscript lists only Bob 1's systems, but the displayed error applies E_n to Φ^{R₁M₁}⊗Φ^{Ã₁B₁}⊗Φ^{R₂M₂}⊗Φ^{Ã₂B₂}, so it acts on both messages; the converse of Theorem 5.4 (Fannes, monotonicity of mutual information) needs CPTP codes, and with merely CP maps postselected teleportation would transmit at Q_i = E_i with no channel use
--   - encoding: Q_i = lim (1/n) log|M_{i,n}|, E_i = lim (1/n) log|Ã_{i,n}| and lim ‖…‖₁ = 0 (p. 72) → Tendsto (fun n => logb 2 m_i(n) / n) atTop (𝓝 Q_i), likewise E_i, and Tendsto of the unhalved trace-norm error to 0; the code sequence is indexed by every n ∈ ℕ (the n = 0 term does not affect a limit); reason: literal limits (not liminf), as printed; same instances
--   - correction: Q₂ − E₁ ⩽ (1/n) I(A₂⟩C₂ⁿ)_ψ in (5.14) → Q₂ − E₂ ≤ (1/n) I(A₂⟩C₂ⁿ)_ψ; reason: typo: the converse in the proof derives (5.16) Q₂ − E₂ ⩽ (1/n)I(A₂⟩C₂ⁿ) + δ_n (p. 83), the achievability part is Theorem 5.3 whose region (5.13) has Q₂ − E₂ < I(A₂⟩C₂), and the line is the 1 ↔ 2 mirror of Q₁ − E₁ ⩽ (1/n)I(A₁⟩C₁ⁿ)
--   - reading: all rate points (Q₁, Q₂, E₁, E₂) satisfying (5.14) → the rate points with Q₁, Q₂, E₁, E₂ ≥ 0 satisfying (5.14); reason: §5.2 (p. 72) defines the rates as limits of (1/n) log of dimensions ≥ 1, so a rate point of the source is nonnegative; the sign conditions only make this explicit (a point such as (−1, 0, 0, 0) is not a rate point, although it satisfies the inequalities (5.14) for one-dimensional A₁, A₂)
--   - encoding: union over n and pure |φ⟩^{A₁A₂A′ⁿD} → union over n ≥ 1 and dimensions k₁, k₂, k_D of A₁ = Fin k₁, A₂ = Fin k₂, D = Fin k_D, with φ a unit vector; reason: every finite-dimensional system is isomorphic to some ℂ^k; n ≥ 1 is implicit in 1/n; same set
--   - encoding: ψ = U_N^{⊗n}|φ⟩ → blockOutState U n φ, the reduced state on A₁A₂C₁ⁿC₂ⁿ of (𝟙 ⊗ U^{⊗n} ⊗ 𝟙)|φ⟩ (isoPow, Eⁿ and D traced out); reason: the entropies in (5.14) involve only these systems; same values
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 5.4, p. 82

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_29.hex_ca.Def_DupuisDecoupling_Broadcast_Entropies
import Definitions.hex_38.hex_6b.Def_DupuisDecoupling_Broadcast_Codes

noncomputable section

namespace DupuisDecoupling.Broadcast

open QAlgorithms

/-- **Theorem 5.4** (regularized capacity region, corrected: `Q₂ − E₂` in (5.14); rates are
nonnegative, as in §5.2), Dupuis, *The decoupling approach to quantum information theory*,
arXiv:1004.1641v1, p. 82. The capacity region for rate-limited quantum transmission of a
broadcast channel `N^{A′→C₁C₂}` (given by its Stinespring extension `U_N`, hence CPTP) is the convex hull of the
union, over block lengths `n ≥ 1` and pure states `|φ⟩^{A₁A₂A′ⁿD}` (finite `A₁, A₂, D`), of the
nonnegative rate points `(Q₁, Q₂, E₁, E₂)` satisfying (5.14) for `|ψ⟩ = U_N^{⊗n}|φ⟩`:
`Q₁ + E₁ ≤ (1/n)H(A₁)_ψ`, `Q₁ − E₁ ≤ (1/n)I(A₁⟩C₁ⁿ)_ψ`, `Q₂ + E₂ ≤ (1/n)H(A₂)_ψ`,
`Q₂ − E₂ ≤ (1/n)I(A₂⟩C₂ⁿ)_ψ`, `Q₁ + Q₂ + E₁ + E₂ ≤ (1/n)H(A₁A₂)_ψ`. -/
theorem theorem_5_4 {A' C1 C2 E : Type}
    [Fintype A'] [DecidableEq A'] [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2]
    [Fintype E] [DecidableEq E]
    (N : Superop A' (C1 × C2))
    (U : Matrix ((C1 × C2) × E) A' ℂ) (hU : IsStinespring N U) :
    capacityRegion N = convexHull ℝ
      {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ k1 k2 kD : ℕ,
        ∃ φ : EuclideanSpace ℂ (((Fin k1 × Fin k2) × (Fin n → A')) × Fin kD),
          ‖φ‖ = 1 ∧ x ∈ region514 n (blockOutState U n φ)} := by sorry

end DupuisDecoupling.Broadcast

end
