-- Prove2me | Theorems.hex_3f.hex_2e.Thm_CityGSW_chain_noise
-- name    : CityGSW.chain_noise
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:05.696911+00:00
-- url     : https://prove2.me/theorems/3f2e4b39-7810-5a0b-977b-5a505d292782
-- title:
--   Additive noise growth of a right-associated product chain
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. Let $(C_1,b_1),\dots,(C_\ell,b_\ell)$ be a list ($\ell\ge0$) in which each $C_i$ is a $B$-noisy encryption of the bit $b_i$ under $t$. Then $C_1\boxdot(C_2\boxdot(\cdots\boxdot(C_\ell\boxdot G)))$, where $C\boxdot C'=C\,G^{-1}(C')$, is an $\ell N B$-noisy encryption of the bit $b_1\wedge\dots\wedge b_\ell$ under $t$.
-- source:
--   cf. J. Alperin-Sheriff, C. Peikert, Faster Bootstrapping with Polynomial Error, CRYPTO 2014, https://eprint.iacr.org/2014/094 (asymmetric multiplication; linear error growth of a chain of products) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Additive noise growth of a product chain** (cf. Alperin-Sheriff–Peikert 2014): if each
`Cᵢ` encrypts the bit `bᵢ` with error at most `B`, the right-associated chain
`C₁ ⊡ (C₂ ⊡ (⋯ ⊡ (C_ℓ ⊡ G)))` encrypts `b₁ ∧ ⋯ ∧ b_ℓ` with error at most `ℓ · N · B`,
`N = |ι| · k`. -/
theorem chain_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (L : List (CT ι k × Bool)) (B : ℕ) (h : ∀ p ∈ L, Noisy t p.1 (bitq k p.2) B) :
    Noisy t (chain (L.map Prod.fst)) (bitq k (L.all Prod.snd))
      (L.length * (Fintype.card ι * k * B)) := by sorry

end CityGSW
