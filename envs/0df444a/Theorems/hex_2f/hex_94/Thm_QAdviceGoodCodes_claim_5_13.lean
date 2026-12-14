-- Prove2me | Theorems.hex_2f.hex_94.Thm_QAdviceGoodCodes_claim_5_13
-- name    : QAdviceGoodCodes.claim_5_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:17.929856+00:00
-- url     : https://prove2.me/theorems/2f94026e-e8cf-59a3-be7a-f2ed9cc46c51
-- title:
--   Claim 5.13 (p. 15): biased distributions are invariant under permutations of the domain
-- statement:
--   Let $p\in[0,1]$ and $\Sigma$ a finite set. For every permutation $\pi$ of $\Sigma$ and every $G:\Sigma\to\{0,1\}$, $\mathrm{Bias}_{p,\Sigma}(G\circ\pi)=\mathrm{Bias}_{p,\Sigma}(G)$; and for every permutation $\pi$ of $[n]\times\Sigma$ and every $G:[n]\times\Sigma\to\{0,1\}$, $\mathrm{Bias}_{n,p,\Sigma}(G\circ\pi)=\mathrm{Bias}_{n,p,\Sigma}(G)$.
--
--   Differences from the source:
--   - reading: π a permutation of Σ^n acting on Bias_{n,p,Σ} → π a permutation of the domain [n] × Σ of the functions G sampled by Bias_{n,p,Σ}; reason: Bias_{n,p,Σ} is a distribution on functions [n] × Σ → {0,1}, so ∘π only typechecks on [n] × Σ; the permutations used (Claim 5.18: translations z ↦ z + z₀ − z₁, acting as (i, σ) ↦ (i, σ + (z₀ − z₁)_i)) are of this form
-- source:
--   arXiv:2602.09385v2, Claim 5.13, p. 15

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Claim 5.13** (arXiv:2602.09385v2, p. 15). For `p ∈ [0, 1]` and a finite set `Σ`: for every
permutation `π` of `Σ` the distributions `Bias_{p,Σ}` and `Bias_{p,Σ} ∘ π` are identical, and for
every permutation `π` of the domain `[n] × Σ` the distributions `Bias_{n,p,Σ}` and
`Bias_{n,p,Σ} ∘ π` are identical. -/
theorem claim_5_13 {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (π : Equiv.Perm Sg) (G : Sg → Bool), biasW p (G ∘ π) = biasW p G) ∧
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n × Sg)) (G : Fin n → Sg → Bool),
      biasN p (fun i σ => G (π (i, σ)).1 (π (i, σ)).2) = biasN p G := by sorry

end QAdviceGoodCodes
