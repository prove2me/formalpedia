-- Prove2me | Theorems.hex_18.hex_66.Thm_MeloNoisyFermion_small_m_convexGaussian
-- name    : MeloNoisyFermion.small_m_convexGaussian
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:02.411069+00:00
-- url     : https://prove2.me/theorems/18667460-06b5-550d-90ad-b920432f522f
-- title:
--   Every even state of $m=1,2,3$ modes is convex-Gaussian (p. 5)
-- statement:
--   For $m\in\{1,2,3\}$, every even state (even density matrix) of $m$ modes is convex-Gaussian.
--
--   Differences from the source:
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Every even state with m = 1, 2, 3 is convex-Gaussian (p. 5), p. 5

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 5: for `m = 1, 2, 3`, every even state is convex-Gaussian. -/
theorem small_m_convexGaussian {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (ρ : Op m)
    (hρ : IsEvenState ρ) : IsConvexGaussian ρ := by sorry

end MeloNoisyFermion
