-- Prove2me | Theorems.hex_32.hex_6b.Thm_MeloNoisyFermion_proposition_2
-- name    : MeloNoisyFermion.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:12.190512+00:00
-- url     : https://prove2.me/theorems/326b990f-b135-59d7-b2c5-7a72b312cf40
-- title:
--   Proposition 2 — convex-Gaussian iff a separable feasible two-copy extension of Program 1 exists
-- statement:
--   A state $\varrho$ of $m$ modes is convex-Gaussian if and only if there is an extension $\varrho_{\rm ext}$ on two copies that is feasible for Program 1 with input $\varrho$ and $n=2$ ($\operatorname{Tr}_2\varrho_{\rm ext}=\varrho$, $\operatorname{Tr}\varrho_{\rm ext}=1$, $\Lambda\varrho_{\rm ext}=0$, $\varrho_{\rm ext}\ge0$) and separable between the two tensor factors: $\varrho_{\rm ext}=\sum_ip_i\tau_i\otimes\varsigma_i$ with $p$ a finite probability vector and $\tau_i,\varsigma_i$ density matrices.
--
--   Differences from the source:
--   - reading: "separable between the tensor-factors" → IsSeparable2: a finite convex combination Σ_i p_i τ_i ⊗ ς_i of products of density matrices of any parity; reason: the proof writes ϱext = Σ_i p_i τ_i ⊗ ς_i with density matrices τ_i, ς_i and a probability distribution p (p. 11)
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Proposition 2, p. 11

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Proposition 2** (arXiv:1208.5334v3, p. 11): a state `ρ` is convex-Gaussian iff Program 1
with input `ρ` and `n = 2` has a feasible extension `ρ_ext` that is separable between the two
tensor factors. -/
theorem proposition_2 {m : ℕ} (ρ : Op m) (hρ : IsDensity ρ) :
    IsConvexGaussian ρ ↔ ∃ ρext, IsProgram1Feasible ρ 2 ρext ∧ IsSeparable2 ρext := by sorry

end MeloNoisyFermion
