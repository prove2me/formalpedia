-- Prove2me | Theorems.hex_08.hex_af.Thm_LocalDecodersFT_lemma_7_2
-- name    : LocalDecodersFT.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:45.233592+00:00
-- url     : https://prove2.me/theorems/08afee94-fdd4-5e90-8684-8a9f02ba6d5f
-- title:
--   Lemma 7.2 — bounded-density two-dimensional layout of the toric-code hierarchy
-- statement:
--   For every even integer coarse-graining factor $n>1$ there are constants $\delta>0$, $C>0$ and $c<\infty$, depending only on $n$, such that for every $L\times L$ torus and number of slices $K$ with $n^K\mid L$ there is a two-dimensional layout of the toric-code hierarchy with the following properties, all distances and lengths being Euclidean on the torus:
--   1. any two distinct sites are at distance at least $\delta$;
--   2. slice-$k$ nearest-neighbour sites are at distance at most $Cn^k$;
--   3. same-slice nearest-neighbour wires of slice $k$ have length at most $Cn^k$;
--   4. promotion wires from slice $k$ to slice $k+1$ have length at most $Cn^{k+1}$;
--   5. at most $c$ wires pass through any point of the torus.
--
--   The hierarchy can therefore be built with a constant density of sites and wires.
--
--   Differences from the source:
--   - reading: O(n^k), O(n^{k+1}) → ≤ C n^k, ≤ C n^{k+1} with C depending only on n (uniform in k, K and L); reason: what the proof gives, and what a constant-density layout requires
--   - reading: wires (with some finite width) and points through which they pass → zero-width polygonal paths; a point passes through a wire if it lies on one of its segments mod Lℤ²; reason: the bound for zero-width paths follows from the street structure of the proof; it does not depend on the width
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 7.2, p. 92

import Mathlib
import Definitions.hex_44.hex_98.Def_LocalDecodersFT_Layout

namespace LocalDecodersFT

/-- Lemma 7.2 (bounded-density layout; arXiv:2609.11457v2, p. 92). For every even integer
coarse-graining factor `n > 1` there are constants `δ > 0`, `C > 0` and `c < ∞`, depending only on
`n`, such that for every `L × L` torus and number of slices `K` with `n^K ∣ L` there is a
two-dimensional layout of the toric-code hierarchy with:
1. any two distinct sites separated by (torus, Euclidean) distance at least `δ`;
2. slice-`k` nearest-neighbour sites separated by distance at most `C n^k`;
3. same-slice nearest-neighbour wires of slice `k` of length at most `C n^k`;
4. promotion wires from slice `k` to slice `k + 1` of length at most `C n^{k+1}`;
5. at most `c` wires passing through any point of the torus. -/
theorem lemma_7_2 (n : ℕ) (hn : Even n) (hn1 : 1 < n) :
    ∃ (δ C : ℝ) (c : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (K L : ℕ), 0 < L → n ^ K ∣ L → ∃ lay : HLayout L n K,
        (∀ x y : HSite, x.Valid L n K → y.Valid L n K → x ≠ y →
          δ ≤ torusDistR L (lay.pos x) (lay.pos y)) ∧
        (∀ x d, x.Valid L n K →
          torusDistR L (lay.pos x) (lay.pos (x.nbr L n d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x d, x.Valid L n K → pathLength (lay.wire (.nn x d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x, x.Valid L n K → x.k + 1 < K →
          pathLength (lay.wire (.up x)) ≤ C * (n : ℝ) ^ (x.k + 1)) ∧
        ∀ z : ℝ × ℝ, {i : WireId | i.Valid L n K ∧ OnPath L z (lay.wire i)}.encard ≤ c := by sorry

end LocalDecodersFT
