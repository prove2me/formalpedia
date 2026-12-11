-- Prove2me | Theorems.hex_2e.hex_c0.Thm_ZSZLPCodes_lemma_D_2
-- name    : ZSZLPCodes.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:11.971243+00:00
-- url     : https://prove2.me/theorems/2ec0e475-a0b0-5edb-a3e5-5c004e043911
-- title:
--   Lemma D.2 — mutual annihilator syzygies vanish
-- statement:
--   Let $G$ be a finite abelian group, $R=\mathbb F_2[G]$, and $p,q,r,s\in R$. With $\mathrm{Ann}(u)=\{t: tu=0\}$ and $K(u,v)=u\,\mathrm{Ann}(v)\cap v\,\mathrm{Ann}(u)$: if
--   $$r,s\in K(p,q)\quad\text{and}\quad p,q\in K(r,s),$$
--   then $p=q=r=s=0$.
--
--   Differences from the source: none.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Lemma D.2, p. 60

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_97.hex_71.Def_ZSZLPCodes_QAbelian

namespace ZSZLPCodes

/-- Lemma D.2 (arXiv:2607.27644v1, p. 60): for a finite abelian group `G` and
`p, q, r, s ∈ R = F₂[G]`, if `r, s ∈ K(p, q)` and `p, q ∈ K(r, s)`, where
`K(u, v) = u Ann(v) ∩ v Ann(u)`, then `p = q = r = s = 0`. -/
theorem lemma_D_2 {G : Type*} [CommGroup G] [Fintype G] (p q r s : GA G)
    (hr : r ∈ K p q) (hs : s ∈ K p q) (hp : p ∈ K r s) (hq : q ∈ K r s) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by sorry

end ZSZLPCodes
