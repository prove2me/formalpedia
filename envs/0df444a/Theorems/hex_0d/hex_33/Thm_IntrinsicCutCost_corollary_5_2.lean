-- Prove2me | Theorems.hex_0d.hex_33.Thm_IntrinsicCutCost_corollary_5_2
-- name    : IntrinsicCutCost.corollary_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:35.616647+00:00
-- url     : https://prove2.me/theorems/0d33fb98-d3f5-5caa-b67f-e0baabc1bd21
-- title:
--   Corollary 5.2: several annuli
-- statement:
--   For every pair of integers $m,L\ge1$ there is a CSS code with parameters
--
--   $$
--   [[n,k,d]]=[[m(16L^2+8L),\,m,\,L+1]]
--   $$
--
--   and an independent generating list with weights at most $132$ and qubit incidences at most $36$ whose contracted Tanner graph has at least $|A|/18$ edges leaving every set $A$ with $0<|A|\le n/2$. Writing $q=\lceil\sqrt m\rceil$, its exact Lüders instrument has a nearest-neighbour Clifford implementation of quantum depth at most $13$, under the ancilla and parity-output conventions of Theorem 5.1, on a square patch of
--
--   $$
--   N=q^2(6L+1)^2<\tfrac92 n
--   $$
--
--   qubits. The parameters satisfy
--
--   $$
--   \frac kn=\frac1{16L^2+8L},\qquad\frac1{16}<\frac{kd^2}n=\frac{(L+1)^2}{16L^2+8L}\le\frac16.
--   $$
--
--   The family includes positive-rate subfamilies of bounded distance and growing-distance subfamilies, all with constant extraction depth.
--
--   Differences from the source:
--   - encoding: a CSS code with parameters [[n,k,d]] → an independent commuting CSS check list on a finite qubit type with n qubits, k = n − dim S and distance d; reason: the paper's parameters of a stabilizer code
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Corollary 5.2, eqs. (5.1)-(5.3), pp. 24-25; Appendix C.4, pp. 51-52

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford

namespace IntrinsicCutCost

open Matrix

/-- Corollary 5.2 (arXiv:2609.39705v2, pp. 24-25, eqs. (5.1)-(5.3)): for all `m, L ≥ 1` there is
a CSS code `[[m(16L² + 8L), m, L + 1]]` with an independent generating list of weight at most
`132` and qubit incidence at most `36` whose contracted Tanner graph has at least `|A|/18` edges
leaving every `A` with `0 < |A| ≤ n/2`; with `q = ⌈√m⌉`, its exact Lüders instrument has a
nearest-neighbour Clifford implementation of quantum depth at most `13` on the square patch of
`N = q²(6L + 1)² < 9n/2` qubits under the conventions of Theorem 5.1; and
`k/n = 1/(16L² + 8L)`, `1/16 < kd²/n = (L + 1)²/(16L² + 8L) ≤ 1/6`. -/
theorem corollary_5_2 (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (∃ (Dq : Type) (_ : Fintype Dq) (_ : DecidableEq Dq) (C : PauliList Dq),
      Fintype.card Dq = m * (16 * L ^ 2 + 8 * L) ∧
      C.Commuting ∧ C.Indep ∧ C.IsCSS ∧ C.k = m ∧ C.distance = (L + 1 : ℕ) ∧
      C.WeightLE 132 ∧ C.IncidenceLE 36 ∧
      (∀ A : Finset Dq, 0 < A.card → (A.card : ℝ) ≤ (Fintype.card Dq : ℝ) / 2 →
        (A.card : ℝ) / 18 ≤ edgeBdryCard C.tannerGraph A) ∧
      ∃ (pos : Dq ↪ Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)) × Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)))
        (c : HwCircuit (gridGraph (⌈Real.sqrt m⌉₊ * (6 * L + 1)) (⌈Real.sqrt m⌉₊ * (6 * L + 1)))
          pos (Fin C.r → ZMod 2)),
        c.IsExact C ∧ c.IsDBTCircuit ∧ c.depth ≤ 13) ∧
    ((⌈Real.sqrt m⌉₊ : ℝ) ^ 2 * (6 * L + 1) ^ 2 < 9 / 2 * ((m : ℝ) * (16 * L ^ 2 + 8 * L))) ∧
    (m : ℝ) / (m * (16 * L ^ 2 + 8 * L)) = 1 / (16 * L ^ 2 + 8 * L) ∧
    (1 : ℝ) / 16 < (m : ℝ) * (L + 1) ^ 2 / (m * (16 * L ^ 2 + 8 * L)) ∧
    (m : ℝ) * (L + 1) ^ 2 / (m * (16 * L ^ 2 + 8 * L)) = ((L : ℝ) + 1) ^ 2 / (16 * L ^ 2 + 8 * L) ∧
    ((L : ℝ) + 1) ^ 2 / (16 * L ^ 2 + 8 * L) ≤ 1 / 6 := by sorry

end IntrinsicCutCost
