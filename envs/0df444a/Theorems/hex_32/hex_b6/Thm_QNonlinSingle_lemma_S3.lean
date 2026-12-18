-- Prove2me | Theorems.hex_32.hex_b6.Thm_QNonlinSingle_lemma_S3
-- name    : QNonlinSingle.lemma_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:17.68437+00:00
-- url     : https://prove2.me/theorems/32b66a0f-a11d-5763-9b62-7e7f4c56e8df
-- title:
--   Lemma S3 — the sequential inversion of (S9) propagates errors linearly
-- statement:
--   For every integer $t\ge2$ there is $C_t>0$ such that for every $d=2^n$, state $\rho$, $0<\eta<1$ and reals $\hat\zeta_2,\dots,\hat\zeta_t$ with $|\hat\zeta_k-\zeta_k|\le\eta$, the values $\hat p_k$ computed in Step 10 of Algorithm S1 (sequential inversion of (S9), $\hat p_1=1$) satisfy $|\hat p_k-p_k|\le C_t\eta$ for $k=2,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: |p̂_k − p_k| = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
--   - encoding: Step 10: substitute ζ̂_2..ζ̂_t into (S9) and solve sequentially → p̂ = invZeta ζ̂, the explicit recursion (S30) p̂_k = kζ̂_k − (1/(k−1)!)Σ_{#π≥2} Π p̂_{ν_i}; reason: (S30) is the paper's own solved form of (S9)
-- source:
--   arXiv:2605.09958v2, Lemma S3, SM p. 6 (PDF 16)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S3, SM p. 6 (PDF 16): if `|ζ̂_k − ζ_k| ≤ η` for `k = 2, …, t`,
the moments `p̂_k` obtained by sequentially inverting (S9) (Step 10 of Algorithm S1) satisfy
`|p̂_k − p_k| = O(η)`, uniformly in the state and the dimension. -/
theorem lemma_S3 (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (η : ℝ) (ζh : ℕ → ℝ),
      IsDensity ρ → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ζh k - zeta ρ k| ≤ η) →
      ∀ k ∈ Finset.Icc 2 t, |invZeta ζh k - moment ρ k| ≤ C * η := by sorry

end QNonlinSingle
