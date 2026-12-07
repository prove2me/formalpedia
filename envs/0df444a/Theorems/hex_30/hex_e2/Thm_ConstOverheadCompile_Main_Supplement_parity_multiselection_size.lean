-- Prove2me | Theorems.hex_30.hex_e2.Thm_ConstOverheadCompile_Main_Supplement_parity_multiselection_size
-- name    : ConstOverheadCompile.Main.Supplement.parity_multiselection_size
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:18:26.643565+00:00
-- url     : https://prove2.me/theorems/30e2443a-2838-58f2-9e5b-cb2fd8eff381
-- title:
--   Weaker version of Holmgren–Rothblum — size-only parity multiselection
-- statement:
--   There are absolute positive integers $C,d$ such that, for every $h\ge1$ and $q\ge0$, a bounded-fan-in Boolean circuit with at most $C(2^h+qh^d)$ gates computes the single output $\bigoplus_{j=1}^q x_{i_j}$ from $2^h$ data bits and $q$ binary indices in $[2^h]$. Indices are zero-based, encoded most-significant bit first using the same selectInput convention as Theorem 17; repeated queries contribute with their multiplicities modulo two. No circuit depth or uniformity bound is required. This is a weaker form of Holmgren–Rothblum's multiselection theorem sufficient for SELECT in Lemma 13. At height $h$ of the gap tree of $N=2^R$ leaves there are $N/2^h$ queries and $2^h$ possible indices (with data bit zero set to zero and padding as needed). Computing their parity, applying a Z gate and uncomputing costs $O(2^h+Nh^d/2^h)$ gates and ancillas. Summing over heights gives $O(N)$ because $\sum_{h\ge1} h^d/2^h$ converges.
-- source:
--   Weaker consequence of Holmgren–Rothblum, Linear-Size Boolean Circuits for Multiselection, CCC 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.11 ; sufficient for Zhang et al., Quantum circuit compilation with constant overhead, STOC submission 397, Appendix C.1, Lemma 13, Eq. (88).

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

open AppendixModels in
theorem parity_multiselection_size :
    ∃ C d : ℕ, 0 < C ∧ 1 ≤ d ∧ ∀ h q : ℕ, 1 ≤ h →
      ∃ c : BoolCircuit (2 ^ h + q * Nat.clog 2 (2 ^ h)) 1,
        c.size ≤ C * (2 ^ h + q * h ^ d) ∧
        ∀ (x : Qubits (2 ^ h)) (i : Fin q → Fin (2 ^ h)),
          c.eval (selectInput x i) 0 =
            (List.ofFn (fun j : Fin q => x (i j))).foldl Bool.xor false := by sorry

end ConstOverheadCompile.Main.Supplement
