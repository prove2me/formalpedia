-- Prove2me | Theorems.hex_2d.hex_33.Thm_ApproxStabilizerRank_weighted_exchange_cover
-- name    : ApproxStabilizerRank.weighted_exchange_cover
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-16T03:39:39.84196+00:00
-- url     : https://prove2.me/theorems/2d331929-b375-5dc7-b7b9-11033afb8ea6
-- title:
--   A weighted covering bound for controlled exchanges with paired 7-bit and 16-bit filters
-- statement:
--   Let $h,t,k$ be nonnegative integers and $n=23t+k$. Give pairs of binary words of length $n$ arbitrary nonnegative weights summing to at most $2$. The following choices can be made simultaneously.
--
--   * Order the coordinates into $t$ triples of lengths $7,8,8$ with $k$ unused coordinates.
--   * Choose a linear map $G:\mathbb F_2^h\to\mathbb F_2^t\times\mathbb F_2^t$ and a list $L_m$ of pairs of $t$-tuples of six-bit labels for each mask $m$.
--   * Choose positive numbers $P(i,j)$ indexed by two nonnegative integers.
--
--   For each pair of words take its XOR. At each triple, let $r$ be the seven-bit part and $s$ the XOR of the two eight-bit parts. The pair passes if every $s$ has even parity. For either part take its first six bits, each added modulo two to its seventh bit. Keep each resulting label when its mask bit is set and replace it by zero otherwise, using the first mask for $r$ and the second for $s$. Write $d_m$ for this pair of tuples.
--
--   If the two mask weights are $i,j$ and $L_m\ne\varnothing$, then
--
--   $$
--   -\frac{13}{11}(i+j)+\frac25\log_2 |L_m|\le1+\log_2 P(i,j).
--   $$
--
--   The sum of $P(|(Gw)_1|,|(Gw)_2|)$ over $w\ne0$ is at most $4\cdot 2^h(0.652)^t$. Summing the weights of passing pairs with $d_{Gw}\notin L_{Gw}$, also summed over all $w\ne0$, gives at most $4\cdot 2^h(n+1)(0.765)^t$.
-- source:
--   New combinatorial estimate for the Proposition 37 argument in the mission Sharp approximate stabilizer rank (https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1). Inspired by the random permutation and activation step in sharp_rank.tex §9. The paired filters, weighted lists and numerical certificates here are a different construction.

import Mathlib

open scoped BigOperators Classical

theorem ApproxStabilizerRank.weighted_exchange_cover
    (H J K : Type) [Fintype H] [Fintype J] [Fintype K] (n : ℕ)
    (hn : Fintype.card ((J × (Fin 7 ⊕ Fin 8 ⊕ Fin 8)) ⊕ K) = n)
    (v : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (hv : ∀ e, 0 ≤ v e) (hs : ∑ e, v e ≤ 2) :
    let A := (J × (Fin 7 ⊕ Fin 8 ⊕ Fin 8)) ⊕ K
    let M := (J → ZMod 2) × (J → ZMod 2)
    let D := (J → Fin 6 → ZMod 2) × (J → Fin 6 → ZMod 2)
    let r := fun (x : A → ZMod 2) (i : J) (j : Fin 7) => x (.inl (i,.inl j))
    let s := fun (x : A → ZMod 2) (i : J) (j : Fin 8) =>
      x (.inl (i,.inr (.inl j))) + x (.inl (i,.inr (.inr j)))
    let ok := fun x => ∀ i, ∑ j, s x i j = 0
    let d := fun (x : A → ZMod 2) (m : M) =>
      ((fun i => if m.1 i = 1 then (fun j : Fin 6 => r x i j.castSucc + r x i (Fin.last 6))
          else 0),
       (fun i => if m.2 i = 1 then (fun j : Fin 6 =>
          s x i j.castSucc.castSucc + s x i (Fin.last 6).castSucc) else 0))
    let wt := fun z : J → ZMod 2 => Fintype.card {i // z i = 1}
    ∃ (G : (H → ZMod 2) →ₗ[ZMod 2] M) (p : A ≃ Fin n)
      (L : M → Finset D) (P : ℕ → ℕ → ℝ),
      (∀ i j, 0 < P i j) ∧
      (∀ m : M, (L m).Nonempty →
        -(13/11 : ℝ) * (wt m.1 + (wt m.2 : ℝ)) + (2/5)*Real.logb 2 (L m).card ≤
          1 + Real.logb 2 (P (wt m.1) (wt m.2))) ∧
      (∑ w, if w = 0 then 0 else P (wt (G w).1) (wt (G w).2)) ≤
        4 * 2^Fintype.card H * (652/1000 : ℝ)^Fintype.card J ∧
      (∑ e, v e * ∑ w, if w = 0 then 0 else
        if ok ((e.1+e.2) ∘ p) ∧ d ((e.1+e.2) ∘ p) (G w) ∉ L (G w)
        then (1 : ℝ) else 0) ≤
        4 * 2^Fintype.card H * (n+1:ℝ) * (765/1000)^Fintype.card J := by sorry
