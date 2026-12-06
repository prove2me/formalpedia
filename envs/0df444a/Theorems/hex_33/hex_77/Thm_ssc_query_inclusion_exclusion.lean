-- Prove2me | Theorems.hex_33.hex_77.Thm_ssc_query_inclusion_exclusion
-- name    : ssc_query_inclusion_exclusion
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.431337+00:00
-- url     : https://prove2.me/theorems/3377ad0d-b692-5bea-8e9c-a356699600e9
-- title:
--   The inclusion–exclusion formula counts exact-cardinality covers
-- statement:
--   The signed sum over subsets of $W$ of the binomial count of disjoint eligible sets equals the number of $r$-element subfamilies of $J$ that cover $W$. In particular its positivity is a decision test. This statement includes the empty-set and zero-budget cases.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, inclusion–exclusion, p. 8

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Nat.Choose.Sum

theorem ssc_query_inclusion_exclusion {n m : ℕ} (sets : Fin m → Finset (Fin n)) (W : Finset (Fin n))
    (J : Finset (Fin m)) (r : ℕ) :
    W.powerset.sum (fun D => (-1:ℤ)^D.card * ((J.filter
      (fun i => Disjoint D (sets i))).card.choose r : ℤ)) =
    (((J.powersetCard r).filter (fun T => W ⊆ Ssc.covered sets T)).card : ℤ) := by sorry
