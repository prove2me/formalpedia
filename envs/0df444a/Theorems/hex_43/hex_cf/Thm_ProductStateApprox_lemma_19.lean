-- Prove2me | Theorems.hex_43.hex_cf.Thm_ProductStateApprox_lemma_19
-- name    : ProductStateApprox.lemma_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:21.609379+00:00
-- url     : https://prove2.me/theorems/43cf41cc-8b8c-5961-9b5f-8e08ee171af8
-- title:
--   Lemma 19 (Self-Decoupling Lemma) (corrected: $(a,b,\vec c)$ and $i$ distributed as prefixes of $\mu^{\wedge k+1}$)
-- statement:
--   Let $X_1,\dots,X_n$ be finite-valued random variables with an arbitrary joint law, $\mu$ a distribution on $[n]$ and $0<k<|\operatorname{supp}\mu|$. With $s=(s_0,s_1,\dots,s_k)\sim\mu^{\wedge k+1}$ (Eq. (32)),
--   $$\mathop{\mathbb E}_{0\le k'<k}\ \mathop{\mathbb E}_{s}\ I(X_{s_0}:X_{s_{k'+1}}|X_{s_1}\dots X_{s_{k'}})\le\frac1k\mathop{\mathbb E}_{s}I(X_{s_0}:X_{-s_0}),$$
--   that is, $(a,b,c_1,\dots,c_{k'})$ is distributed as the first $k'+2$ coordinates of $\mu^{\wedge k+1}$ and $i$ as its first coordinate. This is what the proof (34)-(36) shows. For $\mu$ uniform on its support (every use in the paper's Theorems 6 and 15) the prefixes are $\mu^{\wedge k'+2}$ and the first coordinate is $\mu$, and the statement is the printed (33).
--
--   Differences from the source:
--   - correction: (a, b, c1, …, ck′) ∼ µ^{∧k′+2} on the left and i ∼ µ on the right → (a, b, c1, …, ck′) distributed as the first k′+2 coordinates of µ^{∧k+1} and i as its first coordinate; reason: the printed lemma is false for non-uniform µ: n = 3, k = 2, X1 constant, X2 = X3 a fair bit, µ = (0.98, 0.01, 0.01) gives left side 0.1173 nats > right side 0.0069 nats (DISPROOF.md); (34)-(36) prove the corrected form, which coincides with the printed one for µ uniform on its support
--   - reading: 'classical random variables', 'k < |supp µ|' → finite-valued variables (a pmf on ∀ i, α i) and 0 < k < |supp µ|; reason: the paper's entropies are those of finite-dimensional states; k = 0 makes both sides undefined (empty average, 1/0)
--   - encoding: µ^{∧m} on [n]^m, 0 on tuples with repeated indices → wedge µ m on embeddings Fin m ↪ Fin n; reason: tuples with a repeated index have probability 0
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 19, p. 19

import Mathlib
import Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 19 (Self-Decoupling Lemma), Eq. (33), p. 19, **corrected**. Let `X_1, …, X_n` be
finite-valued random variables with joint law `p`, `µ` a distribution on `[n]` and `0 < k < |supp µ|`.
With `s = (s_0, s_1, …, s_k) ∼ µ^{∧k+1}` (Eq. (32)),
`E_{0≤k'<k} E_s I(X_{s_0} : X_{s_{k'+1}} | X_{s_1} … X_{s_{k'}}) ≤ (1/k) E_s I(X_{s_0} : X_{−s_0})`,
i.e. `(a, b, c_1, …, c_{k'})` is distributed as the first `k'+2` coordinates of `µ^{∧k+1}` and `i`
as its first coordinate. The printed version uses `µ^{∧k'+2}` and `i ∼ µ`; it is false for
non-uniform `µ` (DISPROOF.md) and coincides with this one for `µ` uniform on its support. -/
theorem lemma_19 {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : (∀ i, α i) → ℝ) (hp : IsPMF p) (μ : Fin n → ℝ) (hμ : IsPMF μ) (k : ℕ) (hk : 0 < k)
    (hks : k < suppCard μ) :
    (1 / (k : ℝ)) * ∑ k' : Fin k, ∑ s : Fin (k + 1) ↪ Fin n, wedge μ (k + 1) s *
        cCMI p {s 0} {s ⟨k'.1 + 1, Nat.succ_lt_succ k'.2⟩}
          (Finset.univ.image fun l : Fin k'.1 => s ⟨l.1 + 1, Nat.succ_lt_succ (lt_trans l.2 k'.2)⟩)
      ≤ (1 / (k : ℝ)) * ∑ s : Fin (k + 1) ↪ Fin n,
          wedge μ (k + 1) s * cMI p {s 0} (Finset.univ.erase (s 0)) := by sorry

end ProductStateApprox
