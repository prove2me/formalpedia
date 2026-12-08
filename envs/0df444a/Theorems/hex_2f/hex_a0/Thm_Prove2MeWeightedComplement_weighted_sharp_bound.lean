-- Prove2me | Theorems.hex_2f.hex_a0.Thm_Prove2MeWeightedComplement_weighted_sharp_bound
-- name    : Prove2MeWeightedComplement.weighted_sharp_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:20:45.662544+00:00
-- url     : https://prove2.me/theorems/2fa0c1a8-629c-582d-9655-2a55105eb70f
-- title:
--   Sharp weighted inequality and classification below one
-- statement:
--   For every n ≥ 5 and every symmetric edge weight matrix with zero diagonal and entries in [0,1], let x and y be the algebraic connectivities of the graph and its complement. Then x+y−2xy/n ≥ 1. If x<1 and y<1, equality holds exactly when a pair of vertices has mutual weight strictly between zero and one, with every other edge incident to the first having weight zero and every other edge incident to the second having weight one. [Original source](https://arxiv.org/pdf/2201.04225#page=24) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/barrett-evans-hall-kempton-se/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/barrett-evans-hall-kempton-se/AUDIT.md)
-- source:
--   Barrett–Evans–Hall–Kempton, arXiv:2201.04225, Conjecture 6 and its equality remark, https://arxiv.org/pdf/2201.04225#page=24

import Definitions.hex_33.hex_b3.Def_Prove2MeWeightedComplement

open Prove2MeWeightedComplement

open scoped BigOperators

theorem Prove2MeWeightedComplement.weighted_sharp_bound (n : ℕ) (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let x := algebraicConnectivity w
    let y := algebraicConnectivity (complement w)
    let bound := x+y-2*x*y/(n : ℝ)
    1 ≤ bound ∧ (x < 1 → y < 1 → (bound = 1 ↔ SpectrallyExtreme w)) := by sorry
