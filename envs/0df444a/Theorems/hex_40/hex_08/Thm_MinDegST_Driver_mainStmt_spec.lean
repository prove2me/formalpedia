-- Prove2me | Theorems.hex_40.hex_08.Thm_MinDegST_Driver_mainStmt_spec
-- name    : MinDegST.Driver.mainStmt_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:12.333725+00:00
-- url     : https://prove2.me/theorems/4008c927-3996-56a5-b709-478416059ecf
-- title:
--   Main part of the driver on at least two vertices
-- statement:
--   On a graph with at least two vertices, the main part of the driver takes the relocated input and writes a spanning tree as found by the search, within its stated cost bound.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem mainStmt_spec {Vo n B W Z C K1 K2 c2 B1 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Vo Has)
    (mono : ∀ a b, Has a → a ≤ b → Has b) (top : Has (n - 1))
    (hW : 1 ≤ W) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h1 : σ 1 = B)
    (hI : ∀ p < 3 + 2 * E.length, 1 ≤ p → σ (B + p) = (([n, E.length] ++ pairs E).getD (p - 1) 0 : ℕ))
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0)
    (hQ : ∀ t σ' F, t ≤ mainCost (parOf n E B W Z C K1 K2 c2 B1 P1 P2) W c2 →
      Found (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Has F →
      σ' 1 = ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS : ℤ) →
      σ' (parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS = ((2 * (n - 1) : ℕ) : ℤ) →
      EMem σ' ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS + 1) F → Q t σ') :
    Runs Vo (mainStmt W Z C K1 K2 c2 P1 P2) σ Q := by
  sorry

end MinDegST.Driver
