-- Prove2me | Theorems.hex_0a.hex_96.Thm_CityGSW_fresh_noise
-- name    : CityGSW.fresh_noise
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:01.601629+00:00
-- url     : https://prove2.me/theorems/0a96386e-e022-5c84-bfb1-d787d698f0e4
-- title:
--   Noise of a fresh encryption $AR+\mu G$
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. Let $A\in\mathbb{Z}_q^{\iota\times m}$ with $|(t^{\mathsf T}A)_j|\le B$ for all $j$. Then for every $\mu\in\mathbb{Z}_q$ and every $R\in\{0,1\}^{m\times N}$, the ciphertext $AR+\mu G$ is an $mB$-noisy encryption of $\mu$ under $t$.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (encryption) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Noise of a fresh encryption** (cf. Gentry–Sahai–Waters 2013): if `tᵗ A` has entries of
absolute value at most `B`, then `A R + μ G` with `R ∈ {0,1}^{m × N}` encrypts `μ` under `t`
with error at most `m · B`. -/
theorem fresh_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ} (t : ι → Zq k)
    (A : Matrix ι (Fin m) (Zq k)) (B : ℕ) (hA : ∀ j, absZ ((t ᵥ* A) j) ≤ B)
    (μ : Zq k) (R : Matrix (Fin m) (ι × Fin k) Bool) :
    Noisy t (enc A μ R) μ (m * B) := by sorry

end CityGSW
