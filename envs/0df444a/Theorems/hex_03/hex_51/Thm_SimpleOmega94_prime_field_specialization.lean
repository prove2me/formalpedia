-- Prove2me | Theorems.hex_03.hex_51.Thm_SimpleOmega94_prime_field_specialization
-- name    : SimpleOmega94.prime_field_specialization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:08:14.010488+00:00
-- url     : https://prove2.me/theorems/03511bdc-a676-508e-a728-2f3a865779b7
-- title:
--   Prime-field specialization for $\omega_F < 9/4$
-- statement:
--   Let $F$ be an arbitrary field such that the square matrix multiplication exponent over $F$ satisfies $\omega_F < 9/4$. Then there exists a prime $p$ such that the square matrix multiplication exponent over the finite prime field $\mathbb{F}_p = \mathrm{ZMod}\,p$ also satisfies $\omega_{\mathbb{F}_p} < 9/4$.
--
--   This is Lemma 6.1 (prime-field specialization) of the self-contained proof of $\omega = 9/4$: any rank-$r$ decomposition of $\langle n,n,n\rangle$ over $F$ with $\log_n r < 9/4$ has its entries in a finitely generated $\mathbb{Z}$-subalgebra $A \subset F$; reducing modulo a maximal ideal $\mathfrak{m} \subset A$ gives a finite field $L = A/\mathfrak{m}$ (by Zariski's lemma over the Jacobson ring $\mathbb{Z}$) of prime characteristic $p$ and degree $d = [L:\mathbb{F}_p] < \infty$, and restricting scalars on the $k$-th Kronecker power yields $\mathrm{R}_{\mathbb{F}_p}(\langle n^k,n^k,n^k\rangle) \le d^3 r^k$, hence $\omega_{\mathbb{F}_p} \le \log_n r < 9/4$.
-- source:
--   Self-contained proof of omega = 9/4, Section 6 (Lemma 6.1: Prime-field specialization)

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem prime_field_specialization (F : Type u) [Field F]
    (h : MME.matMulExp F < 9 / 4) :
    ∃ p : ℕ, ∃ (_ : Fact (Nat.Prime p)), MME.matMulExp (ZMod p) < 9 / 4 := by
  sorry

end SimpleOmega94
