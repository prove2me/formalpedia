-- Prove2me | Theorems.hex_36.hex_8a.Thm_CitySHE_fresh_err
-- name    : CitySHE.fresh_err
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:05.902328+00:00
-- url     : https://prove2.me/theorems/368a151b-efd8-5768-b949-32ef9b5620aa
-- title:
--   Errors of fresh and expanded ciphertexts (Claims B.1, B.2)
-- statement:
--   Let $s,t\in F^n$ and $\tilde s=\mathrm{ext}(s)$.
--
--   1. For every $\mu\in F$, $A\in F^{\ell\times n}$ and $e\in F^\ell$, the error of $\mathsf{gswEnc}(s,\mu;A,e)$ for $\mu$ under $s$ is exactly $e$.
--   2. Let $C_{\mathrm{ek},0},\dots,C_{\mathrm{ek},n}$ be matrices whose errors for messages $\mathrm{ext}(t)_i$ under $s$ are $E_0,\dots,E_n$. Then for every $\mu,e\in F$ and $a\in F^n$,
--   $$\mathsf{errV}\bigl(\mathsf{expand}(C_{\mathrm{ek}},(a,\langle a,t\rangle+e+\mu)),\mu,s\bigr)=e\,\tilde s+\sum_{i<n}a_iE_i+(\langle a,t\rangle+e+\mu)\,E_n.$$
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Errors of fresh and expanded ciphertexts** (Claims B.1 and B.2, exact form). The error of
`GSWEnc(s, μ; A, e)` is `e`. If each `C_ek,i` has error `Eᵢ` for message `ext t i`, then
expanding the Regev ciphertext `(a, ⟨a, t⟩ + e + μ)` gives a matrix with error
`e · ext s + Σ_{i<n} aᵢ · Eᵢ + (⟨a, t⟩ + e + μ) · E_n` for message `μ`. -/
theorem fresh_err {q n : ℕ} [NeZero q] (s t : Fin n → ZMod q) :
    (∀ (μ : ZMod q) (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q)) (e : Fin (n + 1) → ZMod q),
      errV (gswEnc s μ A e) μ s = e) ∧
    ∀ (cek : Fin (n + 1) → Mat q n) (E : Fin (n + 1) → Fin (n + 1) → ZMod q),
      (∀ i, errV (cek i) (ext t i) s = E i) →
      ∀ (μ : ZMod q) (a : Fin n → ZMod q) (e : ZMod q),
        errV (expand cek (regEnc t μ a e)) μ s =
          e • ext s + ∑ i : Fin n, a i • E i.castSucc + (a ⬝ᵥ t + e + μ) • E (Fin.last n) := by
  sorry

end CitySHE
