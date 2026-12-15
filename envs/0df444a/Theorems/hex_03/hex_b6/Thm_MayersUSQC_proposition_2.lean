-- Prove2me | Theorems.hex_03.hex_b6.Thm_MayersUSQC_proposition_2
-- name    : MayersUSQC.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:04.901979+00:00
-- url     : https://prove2.me/theorems/03b6aeb9-1e55-5c4f-9665-b04fc1af465f
-- title:
--   Proposition 2 — $p(v)=p(c{:}q)\operatorname{Tr}_Q(E_{q|c}\rho_{c|q})$
-- statement:
--   In the general model of Section 3.4, let $v=(c,q)$ be a view that respects C1 and C2, with $E_{q|c}$ the coarse-grained POVM of C2 and $p(c{:}q)>0$. Then
--   $$p(v)=p(c{:}q)\operatorname{Tr}_Q(E_{q|c}\rho_{c|q}),\qquad\rho_{c|q}=p(c{:}q)^{-1}\sum_{\hat c\mid c(\hat c,q)=c}p(\hat c)|\Psi(\hat c)\rangle\langle\Psi(\hat c)|.$$
--
--   Differences from the source:
--   - reading: ρ_{c|q} = p(c:q)^{−1} Σ … for every view → the identity for p(c:q) > 0; reason: ρ_{c|q} is undefined when p(c:q) = 0
--   - encoding: condition C1 (c depends on q̂ only via q) and C2 → C1 by typing c as a function of (ĉ, q); C2 as the hypothesis IsC2 E′ with E′_{q|c} the coarse-grained POVM; reason: the same conditions
--   - reading: the general model of Section 3.4: a classical tape ĉ, quantum registers H^Q, outcomes q̂ (Section 3.3 works with a finite orthonormal basis) → finite types Ĉ, Q̂ and a finite-dimensional H^Q = ℂ^{dQ}; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 2, p. 365

import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 2 (p. 365): let `v = (c, q)` be any
view on `v̂` that respects conditions C1 and C2. Then `p(v) = p(c:q) Tr_Q(E_{q|c} ρ_{c|q})` (9),
where `ρ_{c|q} = p(c:q)^{−1} Σ_{ĉ | c(ĉ,q) = c} p(ĉ) |Ψ(ĉ)⟩⟨Ψ(ĉ)|` (10) is the renormalized
density matrix on `H^Q` associated with the constraint `c(ĉ, q) = c` (defined when
`p(c:q) > 0`). C1 is built into the model (`c` is a function of `ĉ` and `q`); C2 holds with the
coarse-grained POVM `E_{q|c} = E'`. -/
theorem proposition_2 {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] (M : GeneralModel Ch Qh Q C dQ)
    (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E') (c : C) (q : Q) (hpos : 0 < M.pcq c q) :
    M.probView c q = M.pcq c q * (Matrix.trace (E' c q * M.rhoCQ c q)).re := by sorry

end MayersUSQC
