-- Prove2me | Theorems.hex_34.hex_d2.Thm_QAdvOpNorm_fact_2_2
-- name    : QAdvOpNorm.fact_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:24.915605+00:00
-- url     : https://prove2.me/theorems/34d20d52-fe40-5e84-95fc-0c6edb4490df
-- title:
--   Fact 2.2: one phase-oracle query raises the function database size by at most one
-- statement:
--   Let $R$ contain the query registers and any auxiliary registers. For every integer $P\ge0$, a phase-oracle query $O$ on $OR$ (QROM, $H:[N]\to\mathbb Z_M$) satisfies $O(L_P\otimes\mathcal H_R)\subseteq L_{P+1}\otimes\mathcal H_R$, where $L_P=\mathrm{span}\{|\phi_D\rangle:|D|\le P\}$.
--
--   Differences from the source:
--   - generalization: a phase-oracle query on the query registers (x, u) contained in R → a phase-oracle query whose query (x, u) is any function q of the basis state of R; reason: with R = (X × Z_M) × R′ and q the projection this is the printed query; the Lean statement specializes to it
--   - encoding: O(L_P ⊗ H_R) ⊆ L_{P+1} ⊗ H_R → (Π_{≤P} ⊗ I_R) v = v → (Π_{≤P+1} ⊗ I_R)(O v) = O v; reason: membership in a subspace is invariance under its orthogonal projection
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Fact 2.2, p. 10

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Fact 2.2 (Database size increase for random functions [Zha19]; arXiv:2609.37467v1, p. 10).
Let `R` contain the query registers and any auxiliary registers. For every integer `P ≥ 0`, a
phase-oracle query `O` on `OR` satisfies `O(L_P ⊗ H_R) ⊆ L_{P+1} ⊗ H_R` (QROM, `F = [N] → Z_M`).
The query registers of `R` are read off by the label map `q : R → [N] × Z_M`; membership in
`L_P ⊗ H_R` is `(Π_{≤P} ⊗ I_R) v = v`. -/
theorem fact_2_2 (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (R : Type) [Fintype R] [DecidableEq R]
    (q : R → Fin N × Fin M) (P : ℕ) (v : (Fin N → Fin M) × R → ℂ)
    (hv : tensorId R (projMat (funL N M P)) *ᵥ v = v) :
    tensorId R (projMat (funL N M (P + 1))) *ᵥ ((qromSpace N M hN hM).purPhaseOp q *ᵥ v) =
      (qromSpace N M hN hM).purPhaseOp q *ᵥ v := by sorry

end QAdvOpNorm
