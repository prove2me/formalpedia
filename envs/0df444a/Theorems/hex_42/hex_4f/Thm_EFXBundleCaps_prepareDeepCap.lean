-- Prove2me | Theorems.hex_42.hex_4f.Thm_EFXBundleCaps_prepareDeepCap
-- name    : EFXBundleCaps.prepareDeepCap
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-17T00:22:12.936052+00:00
-- url     : https://prove2.me/theorems/424f8788-effb-5227-8af8-74f26cb0a07d
-- title:
--   Preparing a reserve of unallocated goods
-- statement:
--   Let $k\ge1$ agents have real inclusion-monotone valuations on $m$ goods, and let $r\ge1$ be an integer. For an integer $b\ge3$, let $\delta=1$ if $b\le r+2$ and $0$ otherwise. Assume $bk+(b-1)r-\delta\le m\le k+(b+1)r+b$. There are disjoint bundles $A_i$ satisfying all one-good deletion comparisons. Their unallocated pool $P$ has size at least $(b-1)r$. Each $|A_i|\le 1+\lfloor |P|/r\rfloor$, and no agent strictly prefers any subset of $P$ of size less than $|P|/r$ to its assigned bundle.
-- source:
--   Bundle caps and exceptional goods in envy-free allocation up to any good, manuscript, Section 3, pp. 2–3

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Hall.Finite

open Finset

theorem EFXBundleCaps.prepareDeepCap {I G : Type} [Fintype I] [Fintype G] [DecidableEq G] {b r : ℕ}
    [Nonempty I] (v : I → Finset G → ℝ) (hm : ∀ i, Monotone (v i))
    (hr : 0 < r) (hb : 3 ≤ b)
    (hl : b * Fintype.card I + (b-1)*r ≤ Fintype.card G + (if b ≤ r+2 then 1 else 0))
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*r + b) :
    ∃ A : I → Finset G, (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, ∀ g ∈ A j, v i ((A j).erase g) ≤ v i (A i)) ∧ (b-1)*r ≤ ((univ \ univ.biUnion A)).card ∧
    (∀ i, ((A i).card - 1)*r ≤ ((univ \ univ.biUnion A)).card) ∧
    ∀ i, ∀ X ⊆ (univ \ univ.biUnion A), X.card*r < ((univ \ univ.biUnion A)).card → v i X ≤ v i (A i) := by sorry
