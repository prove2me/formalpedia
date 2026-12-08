-- Prove2me | Theorems.hex_0a.hex_eb.Thm_CityGadget_trapdoor_invert_lwe
-- name    : CityGadget.trapdoor_invert_lwe
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:05.895802+00:00
-- url     : https://prove2.me/theorems/0aebe4d7-a2d7-5c6c-83dd-7d224ad4519d
-- title:
--   LWE inversion with a G-trapdoor
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. For $\bar A\in\mathbb{Z}_q^{n\times\bar m}$, an integer matrix $R\in\mathbb{Z}^{\bar m\times nk}$ and a tag $H\in\mathbb{Z}_q^{n\times n}$ put $A=[\,\bar A\mid HG-\bar AR\,]\in\mathbb{Z}_q^{n\times(\bar m+nk)}$ and $T=\begin{bmatrix}R\\ I\end{bmatrix}\in\mathbb{Z}^{(\bar m+nk)\times nk}$. Let $H_{inv}$ satisfy $H\,H_{inv}=I$, let $w,B\in\mathbb{N}$ be such that every column of $R$ has $\ell_1$-norm $\sum_i|R_{i,p}|\le w$, let $s\in\mathbb{Z}_q^n$ and let $e\in\mathbb{Z}_q^{\bar m+nk}$ have all centred representatives of absolute value at most $B$. If $4(w+1)B<q$, then
--
--   $$\mathrm{trapInvert}_{R,H_{inv}}(s^tA+e^t)=s,\qquad \mathrm{trapInvert}_{R,H_{inv}}(b)=\mathrm{gDecode}(b^tT)^t\,H_{inv}.$$
--
--   This is the deterministic core of LWE inversion with a trapdoor: the condition $4(w+1)B<q$ is the requirement $\|e^tT\|_\infty<q/4$ made explicit in $\ell_1/\ell_\infty$ form (the paper states it through the largest singular value of $R$ and the $\ell_2$ norm).
--
--   **Formalization Note.** Error sizes use `ZMod.valMinAbs`; $R$ is an integer matrix.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **LWE inversion with a G-trapdoor** (deterministic core; cf. Micciancio–Peikert 2012, §4–5).  Let
`A = [Ā | H·G − Ā·R]` with `H` invertible, every column of `R` of `ℓ₁`-norm at most `w`,
and `‖e‖_∞ ≤ B` (centred representatives).  If `4·(w + 1)·B < q = 2^k`, then
`trapInvert` recovers `s` exactly from `b = sᵗ A + eᵗ`. -/
theorem trapdoor_invert_lwe {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (w B : ℕ)
    (hR : ∀ p, ∑ i, (R i p).natAbs ≤ w)
    (s : Fin n → Zq k) (e : Fin mbar ⊕ (Fin n × Fin k) → Zq k)
    (he : ∀ c, (e c).valMinAbs.natAbs ≤ B)
    (hq : 4 * ((w + 1) * B) < 2 ^ k) :
    trapInvert R Hinv (s ᵥ* trapA Abar R H + e) = s := by sorry

end CityGadget
