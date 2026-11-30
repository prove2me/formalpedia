-- Prove2me | Theorems.hex_2c.hex_3a.Thm_IDPDilation_prop11_primal_treedepth
-- name    : IDPDilation.prop11_primal_treedepth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:44:32.81598+00:00
-- url     : https://prove2.me/theorems/2c3ab99a-2360-502e-906f-005fb7d9e402
-- title:
--   Primal treedepth $d$: at most $dm$ nonzeros, and $[A\ I]$ has primal treedepth at most $d+1$ (Koutecký–Lassota–Ligthart, proof of Proposition 11)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have primal treedepth at most $d$, i.e. the primal graph of $A$ (columns as vertices, two columns adjacent when they are both nonzero in some row) has treedepth at most $d$. Let $[A\ I]\in\mathbb Z^{m\times(n+m)}$ be $A$ with the $m\times m$ identity matrix appended. Then
--
--   1. every row of $A$ has at most $d$ nonzero entries, so
--   $$\#\{(i,j)\in[m]\times[n]:A_{ij}\ne0\}\le d\,m ;$$
--   2. the primal treedepth of $[A\ I]$ is at most $d+1$:
--   $$\operatorname{td}_P([A\ I])\le\operatorname{td}_P(A)+1 .$$
--
--   These are the two primal-treedepth facts used in the proof of Proposition 11: the first bounds the cost $T_{\mathrm{mul}}=O(d(n+m))$ of a product $Ax$, the second allows the primal-treedepth algorithm of [HKLV25] and the IDP dilation of [Lig26, Corollary 15] to be applied to $[A\ I]$ at level $d+1$.
--
--   **Formalization Note** The primal graph of $A$ is the dual graph of $A^\top$, so primal treedepth at most $d$ is expressed as `IDPDilation.DualTDLe A.transpose d Finset.univ` with the published recursive definition of dual treedepth; $[A\ I]$ is the platform's `augment A`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 18, proof of Proposition 11 (primal treedepth case): 'Since the number of nonzero entries of A is at most dn (in the case of bounded dual treedepth) or dm (in the case of bounded primal treedepth) ... The primal or dual treedepth of [A, I] is at most one greater than the primal or dual treedepth of A respectively.'

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem prop11_primal_treedepth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A.transpose d Finset.univ) :
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card ≤ d * m ∧
      DualTDLe (augment A).transpose (d + 1) Finset.univ := by sorry

end IDPDilation
