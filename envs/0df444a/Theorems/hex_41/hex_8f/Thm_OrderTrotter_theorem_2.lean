-- Prove2me | Theorems.hex_41.hex_8f.Thm_OrderTrotter_theorem_2
-- name    : OrderTrotter.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:34.395196+00:00
-- url     : https://prove2.me/theorems/418fdbc4-4e67-5347-a849-af2b810fb12c
-- title:
--   Theorem 2: sequential orderings minimize the asymptotic mean per-term nondegenerate leading-order bound for $p\in\{2,4\}$
-- statement:
--   Let $p\in\{2,4\}$, let $H$ be a translation-invariant 1D nearest-neighbour Hamiltonian with Hermitian 2-qubit $h$, $E_{H,p}=\|[H_1,[H_2,\dots,[H_p,H_{p+1}]]]\|$ (A6), and $\tau\ge0$. For $N\ge1$ and an ordering pattern $c\in\{0,1\}^{N+p-1}$ (a chain of $n=N+p$ terms) let
--   $$B_N(c)=\frac1N\,\tau^{p+1}E_{H,p}\sum_{j=1}^{N}|f_p(c_j,\dots,c_{j+p-1})|$$
--   be the per-term nondegenerate leading-order bound (A7), $f_p$ the nondegenerate coefficient of Appendix A. Then (a) both sequential patterns give $B_N(1\cdots1)=B_N(0\cdots0)=\tau^{p+1}E_{H,p}|f_p(1\cdots1)|$ for every $N\ge1$, and (b) $\lim_{N\to\infty}\min_{c\in\{0,1\}^{N+p-1}}B_N(c)=\tau^{p+1}E_{H,p}|f_p(1\cdots1)|$: sequential orderings minimize the asymptotic mean per-term bound.
--
--   Differences from the source:
--   - reading: 'sequential orderings minimize the asymptotic mean per-term nondegenerate leading-order bound' → (a) B_N(1⋯1) = B_N(0⋯0) = τ^{p+1}E_{H,p}|f_p(1⋯1)| for all N ≥ 1 and (b) lim_N min_c B_N(c) equals that value; reason: the asymptotic mean per-term bound is the long-chain limit of the minimum of (A7)/(n − p) (Fact 4, minimum cycle mean via Lemma 7)
--   - encoding: f_p(c′) := β_{p,c,j}, the coefficient of [H_j,[…,[H_{j+p−1},H_{j+p}]]] in Ã^ND_{p,c} / (−(−i)^{p+1}τ^{p+1}) (A4) → fP p c′: the coefficient of the word X_1⋯X_{p+1} in the τ^{p+1} part of e^{−iτΣX} − S^(p)_{c′}(τ) over noncommuting X, divided by −(−i)^{p+1}, computed in the path representation Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ); reason: the matrix coefficient β is not determined when the canonical commutator vanishes; the formal coefficient is the paper's β whenever it is determined and reproduces Facts 1 and 3
--   - encoding: E_{H,p} = ‖[H_j,[…,[H_{j+p−1},H_{j+p}]]]‖ for all j (A6) → the norm computed on the (p+1)-term chain (p + 2 qubits) with local operator h; reason: translation invariance makes it independent of j and of the chain length (A6)
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Theorem 2, p. 23

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

open Filter Topology

namespace OrderTrotter

/-- Theorem 2 (arXiv:2610.03672v1, p. 23; with Fact 4, p. 24). For the second- and fourth-order
Suzuki-Trotter formulas (`p ∈ {2, 4}`) applied to a translation-invariant 1D nearest-neighbour
Hamiltonian (Hermitian `h`) and every `τ ≥ 0`, sequential orderings minimize the asymptotic mean
per-term nondegenerate leading-order bound (A7)
`B_N(c) = (1/N) τ^{p+1} E_{H,p} ∑_{j=1}^{N} |f_p(c_j, …, c_{j+p−1})|`, `c ∈ {0,1}^{N+p−1}`:
(a) for every `N ≥ 1` both sequential patterns `c = 1⋯1` and `c = 0⋯0` give
`B_N(c) = τ^{p+1} E_{H,p} |f_p(1⋯1)|`; (b) `lim_{N→∞} min_{c ∈ {0,1}^{N+p−1}} B_N(c)` equals this
value. -/
theorem theorem_2 (p : ℕ) (hp : p = 2 ∨ p = 4) (h0 : TwoQubit) (hh : h0.IsHermitian) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    (∀ N : ℕ, 1 ≤ N →
      perTermBound h0 p τ N (fun _ => true) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)| ∧
      perTermBound h0 p τ N (fun _ => false) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|) ∧
    Tendsto (fun N : ℕ => minPerTermBound h0 p τ N) atTop
      (𝓝 (τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|)) := by sorry

end OrderTrotter
