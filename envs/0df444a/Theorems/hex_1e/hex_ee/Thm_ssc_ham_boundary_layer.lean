-- Prove2me | Theorems.hex_1e.hex_ee.Thm_ssc_ham_boundary_layer
-- name    : ssc_ham_boundary_layer
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:42.316798+00:00
-- url     : https://prove2.me/theorems/1eee4a59-aad8-5350-9b7a-abf5750a0cf9
-- title:
--   Number of minimum partial matchings of a fixed size
-- statement:
--   For positive j, there are at most binom(n,j) squared times 2 to the power 2j minus one minimum partial matchings of size j.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_layer {m n j : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<j) (F : Finset (Finset (Fin m))) (chosen : ∀ S∈F, BoundaryMinimum src dst root G S)
    (size : ∀ S∈F, S.card=j) :
    F.card≤(n.choose j)^2 * 2^(2*j-1) := by sorry
