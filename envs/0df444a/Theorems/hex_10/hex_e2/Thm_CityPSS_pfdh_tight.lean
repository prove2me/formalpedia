-- Prove2me | Theorems.hex_10.hex_e2.Thm_CityPSS_pfdh_tight
-- name    : CityPSS.pfdh_tight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:53.848682+00:00
-- url     : https://prove2.me/theorems/10e23fcd-73a2-5899-9fb1-2cea48fe6e8c
-- title:
--   Coron-style tight reduction for PFDH
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$, $M$ a finite message space and $R_s$ a finite nonempty salt space. In PFDH the signature on $m$ is $(f^{-1}(H(m,r)),r)$ for a fresh salt $r$, valid iff $f(\sigma)=H(m,r)$, with $H:M\times R_s\to G$ a random oracle. For every signing budget $q_S$, every $t\in\mathbb N$, every $N\ge1$ and every forger $A$ making at most $q_S$ signing queries and any number of hash queries,
--   $$\frac1N\Big(1-\frac1N\Big)^{\lfloor q_S/(t+1)\rfloor}\Big(1-\frac1{|R_s|}\Big)^{t}\,\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{PFDH}}(A)\le\mathrm{Adv}^{\mathrm{ow}}_f(\mathrm{pfdhRed}(q_S,t,N,A)),$$
--   where $\mathrm{Adv}^{\mathrm{ow}}_f(I)=\Pr_{\omega,x}[I_\omega(f(x))=x]$ for uniform $x\in G$ and $\mathrm{pfdhRed}$ is the fixed reduction of the definition file: each message is of embedding type with probability $1/N$; for such a message the first $t$ pre-drawn salts are signable and every other salt is embedded ($H(m,r)=y\cdot f(s(m,r))$); the reduction aborts if asked a $(t+1)$-th signature on an embedding-type message, and outputs $\sigma^*\,s(m^*,r^*)^{-1}$.
-- source:
--   Coron-style reduction after J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062, Section 3 (PFDH). The parametric form and constants are ours, not Coron's stated $1+6q_S/2^{k_0}$ (unverified)

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **Coron-style tight reduction for PFDH (after Cor02, Section 3; explicit constants are
ours, not Coron's `1 + 6 qS / 2^k₀`).** For every automorphism `f`, signing
budget `qS`, list length `t`, bias `1 / N` and forger `A` (any number of hash queries),
```
(1/N) · (1 - 1/N)^⌊qS/(t+1)⌋ · (1 - 1/|Rs|)^t · Adv^{euf-cma}_{PFDH}(A)
    ≤ Adv^{ow}_f(pfdhRed f qS t N A).
```
-/
theorem pfdh_tight {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS t N : ℕ) [NeZero N] (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    (1 / N : ℝ) * (1 - 1 / N) ^ (qS / (t + 1)) * (1 - 1 / Fintype.card Rs) ^ t *
        advPFDH f qS A ≤ advOW f (pfdhRed f qS t N A) := by
  sorry

end CityPSS
