-- Prove2me | Theorems.hex_3d.hex_b0.Thm_CityGSW_mul_error
-- name    : CityGSW.mul_error
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:03.997805+00:00
-- url     : https://prove2.me/theorems/3db02146-9ffe-521a-afd9-4fc4e4685b5e
-- title:
--   Error of a homomorphic product $C_1\cdot G^{-1}(C_2)$
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. For all $t\in\mathbb{Z}_q^{\iota}$, ciphertexts $C_1,C_2\in\mathbb{Z}_q^{\iota\times N}$ and $\mu_1,\mu_2\in\mathbb{Z}_q$, $$\mathrm{err}_t\bigl(C_1 G^{-1}(C_2),\ \mu_1\mu_2\bigr)=\mathrm{err}_t(C_1,\mu_1)\cdot G^{-1}(C_2)+\mu_1\,\mathrm{err}_t(C_2,\mu_2).$$
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (homomorphic multiplication); J. Alperin-Sheriff, C. Peikert, Faster Bootstrapping with Polynomial Error, CRYPTO 2014, https://eprint.iacr.org/2014/094 (gadget-matrix form) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Error of a homomorphic product** (cf. Gentry–Sahai–Waters 2013; Alperin-Sheriff–Peikert
2014): `C₁ ⊡ C₂ = C₁ · G⁻¹(C₂)` encrypts `μ₁ μ₂` with error exactly
`e₁ · G⁻¹(C₂) + μ₁ · e₂`, where `eᵢ = err t Cᵢ μᵢ`. Holds for all `t`, `C₁`, `C₂`, `μ₁`, `μ₂`. -/
theorem mul_error {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) :
    err t (mul C₁ C₂) (μ₁ * μ₂) = err t C₁ μ₁ ᵥ* Ginv C₂ + μ₁ • err t C₂ μ₂ := by sorry

end CityGSW
