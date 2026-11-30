-- Prove2me | Theorems.hex_0c.hex_3a.Thm_IDPDilation_claim_25_1_rescaling
-- name    : IDPDilation.claim_25_1_rescaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:41:45.487791+00:00
-- url     : https://prove2.me/theorems/0c3a3865-b862-5cd9-8d8f-9e7e4b94081a
-- title:
--   Claim 25.1 of [Lig26]: rescaling generators to first coordinate $N'=\Psi\Xi$
-- statement:
--   Let $\Phi,\Psi\in\mathbb Z_{\ge0}$, $\Xi=\operatorname{lcm}\{1,\dots,\Phi\}$, and let $v\in\mathbb Z^{m+1}$ with $1\le v_0\le\Phi$. Then the vector
--
--   $$u=\frac{\Xi}{v_0}\,v$$
--
--   is integral, $u\in\mathbb Z^{m+1}$, and $u$ is a positive integer multiple $u=q\,v$ of $v$, $q\in\mathbb Z_{\ge1}$. Consequently, the rescaled generator $w=\Psi u=\Psi\frac{\Xi}{v_0}v$ satisfies:
--
--   1. $w/\Psi=u\in\mathbb Z^{m+1}$;
--   2. $w_0=\Psi\,\Xi$;
--   3. $w=\Psi q\,v$ with $q\ge1$, so $v$ and $w$ generate the same ray.
--
--   In Claim 25.1 of [Lig26] these are exactly the properties needed of the rescaled generators $w^i$. Their first coordinate is the common value $N'=\Psi\Xi$, $w^i/\Psi$ is an integer point of the intersection of cones (so Lemma 26 applies), and $\operatorname{cone}\{v^i\}=\operatorname{cone}\{w^i\}$.
--
--   **Formalization Note** The integrality of $u$ is stated by giving an integer vector whose real cast equals $\frac{\Xi}{v_0}v$; items 2 and 3 are stated for $w=\Psi u$ as $\Psi u_0=\Psi\Xi$ and $\Psi u=\Psi q v$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 33, proof of Claim 25.1: 'Let Ξ = lcm{1, ..., Φ} ... and choose N' = Ψ·Ξ. ... all v^i must satisfy v^i_0 > 0. Define w^i = Ψ·(Ξ/v^i_0)·v^i for i ∈ [ℓ]. Since v^i_0 ∈ {1, 2, ..., Φ}, it holds that v^i_0 divides Ξ. In particular, w^i/Ψ ∈ Z^d ∩ ⋂ cone U ... Additionally, it holds that w^i_0 = Ψ·Ξ = N'. Since e ∈ cone{v^1, ..., v^ℓ} = cone{w^1, ..., w^ℓ} ...'

import Mathlib

namespace IDPDilation

theorem claim_25_1_rescaling {m Φ Ψ : ℕ} (v : Fin (m + 1) → ℤ) (hv0 : 0 < v 0) (hvΦ : v 0 ≤ Φ) :
    ∃ u : Fin (m + 1) → ℤ,
      (∀ c, ((u c : ℤ) : ℝ) = (((Finset.Icc 1 Φ).lcm id : ℕ) : ℝ) / (v 0 : ℝ) * (v c : ℝ)) ∧
      (Ψ : ℤ) * u 0 = (Ψ : ℤ) * ((Finset.Icc 1 Φ).lcm id : ℕ) ∧
      ∃ q : ℕ, 0 < q ∧ ∀ c, (Ψ : ℤ) * u c = (Ψ : ℤ) * (q * v c) := by sorry

end IDPDilation
