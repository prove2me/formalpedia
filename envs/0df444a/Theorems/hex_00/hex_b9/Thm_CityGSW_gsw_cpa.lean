-- Prove2me | Theorems.hex_00.hex_b9.Thm_CityGSW_gsw_cpa
-- name    : CityGSW.gsw_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:05.648906+00:00
-- url     : https://prove2.me/theorems/00b9b42b-1775-5400-b4fe-b228eafbc3b5
-- title:
--   IND-CPA security of GSW encryption from decision LWE
-- statement:
--   Let $q=2^k$, $k,n,m\ge0$, $N=(n+1)k$, and let $\chi$ be a sampler on $\mathbb{Z}_q$ (a map from a finite nonempty set of uniform coins). For every adversary $\mathcal{A}$ (an arbitrary function of its coins, a public key and a ciphertext), $$\mathrm{Adv}^{\mathrm{cpa}}_\chi(\mathcal{A})\le 2\,\mathrm{Adv}^{\mathrm{lwe}}_{n,m,\chi}(\mathtt{gswRed}\ \mathcal{A})+N\sqrt{q^{\,n+1}/2^m},$$ where $\mathrm{Adv}^{\mathrm{cpa}}_\chi(\mathcal{A})=|\Pr[\mathcal{A}(A,AR+G)=1]-\Pr[\mathcal{A}(A,AR)=1]|$ with $A$ the public key built from uniform $M\in\mathbb{Z}_q^{m\times n}$, uniform $s$, $e\gets\chi^m$ and $b=Ms+e$, and $R$ uniform in $\{0,1\}^{m\times N}$; the LWE instance has dimension $n$, $m$ samples, uniform secret and errors from $\chi$; and `gswRed` $\mathcal{A}$ is the fixed distinguisher of the definitions file: it uses its challenge $(M,b)$ as public key, encrypts a uniform bit with fresh coins, runs $\mathcal{A}$ once and outputs whether $\mathcal{A}$ guessed the bit.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (security from LWE and the leftover hash lemma); O. Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (decision LWE) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **IND-CPA security of GSW encryption** (cf. Gentry–Sahai–Waters 2013): for every adversary
`A`, with `N = (n + 1) · k` and `q = 2^k`,
`Adv^cpa(A) ≤ 2 · Adv^lwe_{n,m,χ}(gswRed A) + N · √(q^(n+1) / 2^m)`,
where `gswRed A` is the fixed reduction of the definitions file. -/
theorem gsw_cpa {k n m : ℕ} (χ : Samp k) (A : CPAAdv k n m) :
    advCPA χ A ≤
      2 * advLWE χ (gswRed A) +
        (((n + 1) * k : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ (n + 1) / 2 ^ m) := by sorry

end CityGSW
