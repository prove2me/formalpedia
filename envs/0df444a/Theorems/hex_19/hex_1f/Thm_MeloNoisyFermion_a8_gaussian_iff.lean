-- Prove2me | Theorems.hex_19.hex_1f.Thm_MeloNoisyFermion_a8_gaussian_iff
-- name    : MeloNoisyFermion.a8_gaussian_iff
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:04.610649+00:00
-- url     : https://prove2.me/theorems/191fcb0b-5d07-533e-8fb5-ade84412afe0
-- title:
--   $\varrho_{a_8}(p)$ is Gaussian only for $p=1$ (p. 12)
-- statement:
--   For $p\in[0,1]$, the state $\varrho_{a_8}(p)$ is a fermionic Gaussian state if and only if $p=1$ (where $\varrho_{a_8}(1)=I/16$).
--
--   Differences from the source:
--   - reading: "ϱa8 is Gaussian only for p = 1" → IsGaussian (ρa8 p) ↔ p = 1 for p ∈ [0, 1]; reason: "only for" gives the forward direction; the reverse holds because ϱ_a8(1) = I/16 is the Gaussian state with λ = 0
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, ϱ_a8 is Gaussian only for p = 1 (p. 12), p. 12

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 12: for `p ∈ [0, 1]`, `ρ_a8(p)` is Gaussian iff `p = 1`. -/
theorem a8_gaussian_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsGaussian (rhoA8 p) ↔ p = 1 := by sorry

end MeloNoisyFermion
