-- Prove2me | Theorems.hex_07.hex_52.Thm_MeloNoisyFermion_a8_convexGaussian_of_ge
-- name    : MeloNoisyFermion.a8_convexGaussian_of_ge
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:14.795418+00:00
-- url     : https://prove2.me/theorems/07528359-389e-55e9-a93d-d7bc07718ef6
-- title:
--   $\varrho_{a_8}(p)\in S$ and is a convex combination of at most $48$ pure Gaussian states for every $p\in[8/9,1]$ (pp. 15–16)
-- statement:
--   For every $p$ with $8/9\le p\le1$, the depolarized ancilla $\varrho_{a_8}(p)=(1-p)|a_8\rangle\langle a_8|+p\,I/16$ lies in
--   $$S=\operatorname{conv}\{\varphi_i(x):i=1,2,3,\ x\in\{0,1\}^4\},$$
--   and $\varrho_{a_8}(p)$ is a convex combination of at most $48$ pure Gaussian states; in particular it is convex-Gaussian.
--
--   Differences from the source:
--   - reading: "for p ≥ 8/9" for the state ϱ_a8(p) of Eq. (21), which is defined for 0 ≤ p ≤ 1 → 8/9 ≤ p ≤ 1; reason: Eq. (21) restricts p to [0, 1]; the whole range p ∈ [8/9, 1] is covered
--   - reading: "Defining in a similar fashion S2, S3, φ2(x) and φ3(x)" (p. 15) → φ_i(x) built from the joint eigenprojectors |x⟩_i⟨x|_i of i c_a c_b over the pairs of π_2 = (1,3),(2,4),(5,7),(6,8) and π_3 = (1,4),(2,3),(5,8),(6,7), the supports of M_2, M_3 (p. 14); reason: φ_2, φ_3 are not written out; they are the extreme points of S̄_2, S̄_3, obtained from φ_1 by the permutations P12 ⊕ P12 and P13 ⊕ P13 of Eq. (25)
--   - encoding: x summed over its three-bit binary expansion x = 0..7 (Eq. (27)) → x ranges over {0,1}^4; reason: φ_i(x) = φ_i(¬x), so both index sets give the same 24 points and the same convex hull
--   - reading: "a decomposition of ϱa8(p) in terms of at most 48 pure Gaussian states" → ∃ k ≤ 48, HasGaussDecomp k (ρa8 p); reason: a convex combination of k ≤ 48 pure Gaussian states
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, ϱ_a8(p) is convex-Gaussian for p ≥ 8/9 (p. 15), p. 15

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Main goal** (arXiv:1208.5334v3, pp. 15–16): for every `p ∈ [8/9, 1]`, the depolarized
ancilla `ρ_a8(p) = (1 − p)|a8⟩⟨a8| + p I/16` lies in `S = conv{φ_i(x)}` (Eq. (27)), and it is a
convex combination of at most `48` pure Gaussian states (in particular it is convex-Gaussian). -/
theorem a8_convexGaussian_of_ge (p : ℝ) (hp : 8 / 9 ≤ p) (hp1 : p ≤ 1) :
    rhoA8 p ∈ setS ∧ ∃ k ≤ 48, HasGaussDecomp k (rhoA8 p) := by sorry

end MeloNoisyFermion
