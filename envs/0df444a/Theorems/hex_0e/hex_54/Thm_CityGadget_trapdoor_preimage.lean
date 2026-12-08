-- Prove2me | Theorems.hex_0e.hex_54.Thm_CityGadget_trapdoor_preimage
-- name    : CityGadget.trapdoor_preimage
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:01.982984+00:00
-- url     : https://prove2.me/theorems/0e54cb8e-cd42-5bed-b973-23e0f3c0c73d
-- title:
--   Preimages with a G-trapdoor (deterministic)
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. For $\bar A\in\mathbb{Z}_q^{n\times\bar m}$, an integer matrix $R\in\mathbb{Z}^{\bar m\times nk}$ and a tag $H\in\mathbb{Z}_q^{n\times n}$ put $A=[\,\bar A\mid HG-\bar AR\,]\in\mathbb{Z}_q^{n\times(\bar m+nk)}$ and $T=\begin{bmatrix}R\\ I\end{bmatrix}\in\mathbb{Z}^{(\bar m+nk)\times nk}$. Let $H_{inv}$ satisfy $H\,H_{inv}=I$ and let $u\in\mathbb{Z}_q^n$. The integer vector $x=T\cdot G^{-1}(H_{inv}u)$, where $G^{-1}$ is bit decomposition, satisfies
--
--   1. $A\,x=u \pmod q$;
--   2. $|x_i|\le\sum_p|R_{i,p}|$ for every index $i$ of the top block ($i<\bar m$);
--   3. $x_p\in\{0,1\}$ for every index $p$ of the bottom block.
--
--   So a trapdoor solves the inhomogeneous SIS problem for $A$ with an explicit norm bound. The algorithm is deterministic and its outputs leak $R$; it is the algebraic part of preimage sampling, not the Gaussian sampler of Micciancio–Peikert or Gentry–Peikert–Vaikuntanathan.
--
--   **Formalization Note.** $x$ is `trapPreimage R Hinv u`, an integer vector indexed by `Fin mbar ⊕ (Fin n × Fin k)`.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **Preimages with a G-trapdoor** (deterministic version; solves ISIS for `A`;
cf. Micciancio–Peikert 2012, §4–5).  For `A = [Ā | H·G − Ā·R]` with `H` invertible and any syndrome `u`, the integer
vector `x = [R; I]·G⁻¹(H⁻¹u)` satisfies `A x = u (mod q)`; its top part is bounded by the
row `ℓ₁`-norms of `R` and its bottom part is binary. -/
theorem trapdoor_preimage {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (u : Fin n → Zq k) :
    trapA Abar R H *ᵥ castVec k (trapPreimage R Hinv u) = u ∧
      (∀ i, |trapPreimage R Hinv u (Sum.inl i)| ≤ ∑ p, |R i p|) ∧
      (∀ p, trapPreimage R Hinv u (Sum.inr p) = 0 ∨
        trapPreimage R Hinv u (Sum.inr p) = 1) := by sorry

end CityGadget
