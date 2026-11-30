-- Prove2me | Theorems.hex_3e.hex_32.Thm_IDPDilation_nblock_value_separable
-- name    : IDPDilation.nblock_value_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:55.927308+00:00
-- url     : https://prove2.me/theorems/3e32814d-c24b-5c63-9149-ee9274b17664
-- title:
--   The value function of an $n$-block diagonal integer program is the sum of the $n$ block value functions
-- statement:
--   Let $D_1,\dots,D_n\in\mathbb Z^{m\times n'}$ and let $A=\mathrm{diag}(D_1,\dots,D_n)$ be the block-diagonal matrix whose rows are indexed by pairs $(i,a)\in[n]\times[m]$ and whose columns are indexed by pairs $(i,b)\in[n]\times[n']$:
--
--   $$A_{(i,a),(i',b)}=\begin{cases}(D_i)_{ab}&i=i',\\0&i\ne i'.\end{cases}$$
--
--   Let $f_1,\dots,f_n$ be separable convex objectives on $\mathbb R^{n'}$ with values in $\mathbb R\cup\{+\infty\}$, and let $f$ be the separable objective with $f(x)=\sum_if_i(x_i)$, where $x_i$ is the $i$-th column block. Assume each block value function is finite on all right-hand sides. Then for all $r,z$ and $M\in\mathbb Z_{\ge0}$,
--
--   $$h_{A,f,r,M}(z)=\sum_{i=1}^n h_{D_i,f_i,r_i,M}(z_i),\qquad h_{B,g,r,M}(z)=\inf\{g(x):Bx=r+Mz,\ x\text{ integral}\},$$
--
--   where $r_i,z_i$ are the $i$-th row blocks.
--
--   This is the decomposition used in the proof of Theorem 2 of [Lig26]: the value function of $\mathrm{diag}([D_1,I],\dots,[D_n,I])$ is the sum of the value functions of the individual blocks. Hence convex extensibility of every block (Theorem 1) yields convex extensibility of the whole value function.
--
--   **Formalization Note** The block index pairs are identified with `Fin R` and `Fin N` through arbitrary equivalences `er`, `ec`. $A$ and $f$ are specified through these equivalences, the value function is `FourBlockIP.FPT.valueFn` (an `EReal` infimum), and finiteness is `EverywhereFinite`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, p. 22, proof of Theorem 2 (two-stage stochastic IP): 'Since the value function in (12) is the sum of value functions for constraint matrices of the form [Di, I] ∈ {−∆, …, ∆}^{t×(s+t)}, Theorem 1 guarantees that (12) is convex extensible'. Value function (12) / (5) of the mission source. Generalizes IDPDilation.block_value_separable from 2 to n blocks.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem nblock_value_separable {n m nn R N : ℕ}
    (D : Fin n → Matrix (Fin m) (Fin nn) ℤ) (A : Matrix (Fin R) (Fin N) ℤ)
    (er : Fin n × Fin m ≃ Fin R) (ec : Fin n × Fin nn ≃ Fin N)
    (hA : ∀ i a i' b, A (er (i, a)) (ec (i', b)) = if i = i' then D i a b else 0)
    (fi : Fin n → SepConvexExt nn) (f : SepConvexExt N)
    (hf : ∀ i b, f.coord (ec (i, b)) = (fi i).coord b)
    (hfin : ∀ i, EverywhereFinite (D i) (fi i))
    (r z : Fin R → ℤ) (M : ℕ) :
    valueFn A f r M z =
      ∑ i, valueFn (D i) (fi i) (fun a => r (er (i, a))) M (fun a => z (er (i, a))) := by sorry

end IDPDilation
