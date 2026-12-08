-- Prove2me | Theorems.hex_05.hex_0e.Thm_TeleMetrology_eq_62
-- name    : TeleMetrology.eq_62
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:45.216883+00:00
-- url     : https://prove2.me/theorems/050e4d4d-d3b6-5b16-9da3-25341b70f664
-- title:
--   Eq. (62): multiparameter SQL $I_\Theta(\rho^n_{ab})\le nI_\Theta(\rho_{\mathcal E})$ (corrected: jointly teleportation-covariant family)
-- statement:
--   Let $\Omega\subseteq\mathbb R^m$ be open and $(\mathcal E_\Theta)_{\Theta\in\Omega}$ jointly teleportation-covariant channels $\mathbb C^d\to\mathbb C^{d'}$ whose Choi matrices are $C^1$ in $\Theta$ on $\Omega$. For every $n$, every valid adaptive protocol with $n$ probings and every $\Theta\in\Omega$, the QFI matrices of Eq. (54) satisfy
--   $$I_\Theta(\rho^n_{ab})\le n\,I_\Theta(\rho_{\mathcal E})$$
--   in the Loewner order: $n\,I_\Theta(\rho_{\mathcal E_\Theta})-I_\Theta(\rho^n_{ab}(\Theta))$ is positive semidefinite.
--
--   Differences from the source:
--   - correction: E_θ teleportation-covariant: for each teleportation unitary U some unitary V with E_θ(UρU†) = V E_θ(ρ) V† (Eq. (2), p. 2), V allowed to depend on θ → jointly teleportation-covariant: for each U one V for every parameter value (IsJointlyTeleCovariant; IsJointlyDispCovariant for bosonic channels); reason: evidence: Lemma 1's Λ̄ is θ-independent (PDF 2), built from the teleportation LOCC with Bob's corrections V_k (Fig. 2-3 captions, PDF 3, 7), which is θ-independent only if V_k is; footnote [62] excludes loss parameters, whose corrections depend on η. Counterexample to the printed statement: E_θ(ρ) = e^{-iθZ/2} ρ e^{iθZ/2} is covariant at each θ with B(ρ_{E_θ}) = 1, but n sequential uses on |+⟩ give QFI n² > n for n ≥ 2. Excluded cases: families whose correction unitaries depend on the parameter (e.g. unitary or loss-parameter families); every family the paper treats satisfies the premise
--   - reading: a channel E_Θ depending on the multiparameter Θ, QFI matrix with ∂ρ/∂θ_µ (Eq. (54)) → Θ ranges over an open set Ω ⊆ ℝ^m, the Choi matrix is C¹ on Ω, finite dimension; reason: Eq. (54) presupposes the derivatives; Sec. III defines the QFI matrix only for finite-dimensional states (no asymptotic version)
--   - encoding: adaptive protocol P = {Λ_0, …, Λ_n} with dynamic registers a, b (Fig. 1, Eq. (25)); outputs averaged over measurement outcomes → Protocol d d' n: arbitrary finite register types per round, initial state ρ0 of register plus first probe, CPTP maps Λ i, final CPTP map Λfin to an arbitrary finite output; Λ_n = Λfin ∘ Λ (n−1); reason: Lean convention; every protocol of the paper is one of these and conversely
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (62), p. 12

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
import Definitions.hex_a7.hex_e6.Def_TeleMetrology_QFIMatrix

namespace TeleMetrology

/-- **Eq. (62)**, p. 12 (arXiv:1609.02160v3), with the joint teleportation-covariance
correction: for a family `E_Θ` of jointly teleportation-covariant channels `ℂ^d → ℂ^{d'}`
depending on a multiparameter `Θ` in an open set `Ω ⊆ ℝ^m`, with Choi matrix `C¹` in `Θ`, the QFI
matrix of the output of every valid adaptive protocol with `n` probings satisfies
`I_Θ(ρ^n_ab) ≤ n I_Θ(ρ_E)` in the Loewner order (QFI matrices as in Eq. (54)). -/
theorem eq_62 (d d' m n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (E : EuclideanSpace ℝ (Fin m) → Chan (Fin d) (Fin d')) (hΩ : IsOpen Ω)
    (hE : ∀ t ∈ Ω, IsCPTP (E t)) (hcov : IsJointlyTeleCovariant (fun t : Ω => E t))
    (hC1 : ∀ i j, ContDiffOn ℝ 1 (fun t => choi (E t) i j) Ω)
    (P : Protocol d d' n) (hP : P.IsValid) (Θ : EuclideanSpace ℝ (Fin m)) (hΘ : Θ ∈ Ω) :
    ((n : ℝ) • qfiMatrix (fun t => choi (E t)) Θ -
      qfiMatrix (fun t => P.output (E t)) Θ).PosSemidef := by sorry

end TeleMetrology
