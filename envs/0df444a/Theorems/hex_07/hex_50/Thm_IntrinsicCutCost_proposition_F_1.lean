-- Prove2me | Theorems.hex_07.hex_50.Thm_IntrinsicCutCost_proposition_F_1
-- name    : IntrinsicCutCost.proposition_F_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.909083+00:00
-- url     : https://prove2.me/theorems/07507965-91c6-5a1f-9b9d-8f81561899a1
-- title:
--   Proposition F.1: weighted-cut certificate
-- statement:
--   Let $W_1,\dots,W_m$ be hardware regions with weights $w_i\ge0$ and let $y_v\ge0$ be vertex potentials such that every hardware edge $uv$ satisfies
--
--   $$
--   \sum_{i:\,uv\in\partial W_i}w_i\le y_u+y_v,
--   $$
--
--   and $\sum_vy_v>0$. Every exact circuit $C$ of Definition 2.2 for a stabilizer code with independent commuting signed generators satisfies
--
--   $$
--   \operatorname{depth}(C)\ge T_2(C)\ge\frac{\sum_iw_i\,\chi_{Q\cap W_i}(S)}{2\sum_vy_v},
--   $$
--
--   where $T_2(C)$ is the largest number, over nonzero branches, of layers containing a two-qubit operation. If every two-qubit operation of $C$ is a CNOT, a CZ, or a projective measurement of one two-qubit Pauli operator, the factor $2$ can be removed.
--
--   Certificates combine several narrow places of a hardware graph into one exactly checkable depth bound.
--
--   Differences from the source: none.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Proposition F.1, eqs. (F.1)-(F.2), p. 65

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

namespace IntrinsicCutCost

open Matrix

/-- Proposition F.1 (arXiv:2609.39705v2, p. 65, eqs. (F.1)-(F.2)): weighted-cut certificate.  Let
`W_1, …, W_m` be hardware regions with weights `w_i ≥ 0` and `y ≥ 0` vertex potentials with
`∑_{i : uv ∈ ∂W_i} w_i ≤ y_u + y_v` on every hardware edge and `∑_v y_v > 0`.  Every exact circuit
satisfies `depth(C) ≥ T₂(C) ≥ ∑_i w_i χ_{Q∩W_i}(S) / (2 ∑_v y_v)`, and without the factor `2`
when every two-qubit operation is a CNOT, a CZ or a projective two-qubit Pauli measurement. -/
theorem proposition_F_1 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    c.T2 ≤ c.depth ∧
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (2 * ∑ v, y v) ≤ c.T2 ∧
    (c.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo) →
      (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2) := by sorry

end IntrinsicCutCost
