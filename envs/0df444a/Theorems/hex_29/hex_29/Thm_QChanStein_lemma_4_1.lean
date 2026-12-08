-- Prove2me | Theorems.hex_29.hex_29.Thm_QChanStein_lemma_4_1
-- name    : QChanStein.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:59.196717+00:00
-- url     : https://prove2.me/theorems/29297443-bed3-514f-bafe-f3be14433f56
-- title:
--   Lemma 4.1 — normalized testing slack: $\Delta_n(\lambda)$ is the least normalized positive Choi slack, attained by a permutation-invariant slack
-- statement:
--   **Lemma 4.1 (Normalized testing slack).** Let $\mathcal N,\mathcal M:A\to B$ be CPTP, $N_n=(J^{\mathcal N})^{\otimes n}$, $M_n=(J^{\mathcal M})^{\otimes n}$. For every $n\ge1$ and $\lambda>0$,
--   $$\Delta_n(\lambda)=\min\{h:\ Z\ge0,\ N_n\le\lambda M_n+Z,\ \operatorname{Tr}_{B^n}Z=h1_{A^n}\}\qquad(4.4),$$
--   the minimum being attained. Equivalently, $\Delta_n(\lambda)$ is the least $h\ge0$ for which $N_n\le\lambda M_n+hQ$ with $Q$ a channel Choi operator ($Q\ge0$, $\operatorname{Tr}_{B^n}Q=1_{A^n}$). An optimal slack $Z$ can be chosen permutation invariant: invariant under every permutation of the $n$ slots acting simultaneously on the input and output factors.
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: Δ_n(λ) defined as a maximum (4.2) → Delta: supremum of the nonempty, bounded set of parallel scores; reason: the maximum is attained (p. 9), so it equals the supremum
--   - encoding: min{…} (4.4) and 'the least h ≥ 0' → IsLeast of the feasible sets at Delta n λ N M; reason: IsLeast says the value is feasible (attained) and a lower bound
--   - encoding: Q a channel Choi operator → Q ∈ Kall a b n (Q ≥ 0, Tr_{B^n} Q = 1); reason: Choi operators of channels A^n → B^n
--   - encoding: permutation-invariant slack → Z.submatrix (x ∘ π, y ∘ π) = Z for every π ∈ Perm (Fin n); reason: joint permutation of the input–output slot pairs
-- source:
--   arXiv:2609.30268v1, Lemma 4.1, p. 9

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Lemma 4.1 (Normalized testing slack), arXiv:2609.30268v1, p. 9. For every `n ≥ 1` and
`λ > 0`: `Δ_n(λ) = min{h : Z ≥ 0, N_n ≤ λM_n + Z, Tr_{B^n} Z = h 1_{A^n}}` (4.4), the minimum
attained; equivalently `Δ_n(λ)` is the least `h ≥ 0` with `N_n ≤ λM_n + hQ` for a channel Choi
operator `Q`; and an optimal slack can be chosen invariant under every simultaneous permutation of
the `n` input–output slot pairs. -/
theorem lemma_4_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) :
    IsLeast {h : ℝ | ∃ Z : Matrix (Idx a b n) (Idx a b n) ℂ, Z.PosSemidef ∧
        (l • choiPow M n + Z - choiPow N n).PosSemidef ∧
        ptraceB Z = (h : ℂ) • (1 : Matrix (Fin n → a) (Fin n → a) ℂ)} (Delta n l N M) ∧
    IsLeast {h : ℝ | 0 ≤ h ∧ ∃ Q ∈ Kall a b n,
        (l • choiPow M n + h • Q - choiPow N n).PosSemidef} (Delta n l N M) ∧
    ∃ Z : Matrix (Idx a b n) (Idx a b n) ℂ, Z.PosSemidef ∧
      (l • choiPow M n + Z - choiPow N n).PosSemidef ∧
      ptraceB Z = ((Delta n l N M : ℝ) : ℂ) • (1 : Matrix (Fin n → a) (Fin n → a) ℂ) ∧
      ∀ π : Equiv.Perm (Fin n),
        Z.submatrix (fun p : Idx a b n => (p.1 ∘ π, p.2 ∘ π))
          (fun p : Idx a b n => (p.1 ∘ π, p.2 ∘ π)) = Z := by sorry

end QChanStein
