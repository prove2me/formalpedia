-- Prove2me | Theorems.hex_30.hex_36.Thm_AdessoEoF_corollary_S10
-- name    : AdessoEoF.corollary_S10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:16.403829+00:00
-- url     : https://prove2.me/theorems/303630ce-65cd-5ba4-a172-7b7fa5a11da8
-- title:
--   Corollary S10 — Gaussian measurements are optimal for $J$ and $D$ when a symplectic eigenvalue is $1/2$
-- statement:
--   Let $\rho_{AB}$ be a two-mode Gaussian state whose covariance matrix has a symplectic eigenvalue equal to $1/2$. Then
--
--   $$
--   J(A|B)=J^G(A|B),\qquad D(A|B)=D^G(A|B),
--   $$
--
--   and the same holds with $A$ and $B$ exchanged. Gaussian measurements are optimal for quantum discord on this class.
--
--   Differences from the source:
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: infimum over all POVMs $\{\Pi_k\}$ (continuous outcomes allowed) → POVMs given by a positive-operator-valued density on a measurable outcome space; reason: every POVM on a separable space has such a density with respect to a finite measure
--   - reading: Gaussian measurements: general-dyne with a pure Gaussian seed, including homodyne as a limit → supremum over general-dyne measurements with pure seeds; reason: homodyne enters as a limit; the supremum is unchanged
--   - encoding: real correlation quantities → differences in the extended reals; reason: all terms are finite for Gaussian states
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Corollary S10, p. 19

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian
import Definitions.hex_f9.hex_fb.Def_AdessoEoF_Discord

namespace AdessoEoF

/-- **Corollary S10 (optimality of Gaussian measurements for discord).** arXiv:2608.01909v3,
Corollary S10, p. 19. Let `ρ_AB` be a two-mode Gaussian state whose covariance matrix has a
symplectic eigenvalue equal to `1/2`. Then `J(A|B) = J^G(A|B)` and `D(A|B) = D^G(A|B)`; the same
holds with `A` and `B` exchanged. -/
theorem corollary_S10 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
    (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hρ : IsGaussian2 ρ d V)
    (hν : ∃ μ ∈ sympRoots Ω2 V, ‖μ‖ = 1 / 2) :
    Jcl ρ = JG ρ ∧ discordQ ρ = discordG ρ ∧
      Jcl (swapState ρ) = JG (swapState ρ) ∧ discordQ (swapState ρ) = discordG (swapState ρ) := by sorry

end AdessoEoF
