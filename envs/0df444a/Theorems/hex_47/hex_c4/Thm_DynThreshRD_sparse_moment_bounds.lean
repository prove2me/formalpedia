-- Prove2me | Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
-- name    : DynThreshRD.sparse_moment_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:12.108158+00:00
-- url     : https://prove2.me/theorems/47c4b0a8-000e-501d-825d-94eda86e4d22
-- title:
--   Conditional moment bounds and local tail integrability for the one-visit model
-- statement:
--   Both first and second response moments and their cross moment are constant in the forced running variable. The conditional outcome second moment has a geometric history envelope. At positive periods the outcome mean is independent of the assigned action, while flipping treatment adds one to its return. The local tail integrability condition holds.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumptions 4–6 and Lemma C.7, pp. 60–61, evaluated for the sparse one-visit model.

import Theorems.hex_d8.hex_75.Thm_DynThreshRD_sparse_forced_returns
import Theorems.hex_6f.hex_e0.Thm_DynThreshRD_sparse_label_envelope
import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_moment_bounds :
    (∀ (t : ℕ) (s : PHist t) (z : EReal) (a : Bool),
      (∀ R : Resp, Q model ⊤ (1/2) 0 R t s z a = Q model ⊤ (1/2) 0 R t s 0 a ∧
        m2 model ⊤ (1/2) 0 R t s z a = m2 model ⊤ (1/2) 0 R t s 0 a) ∧
      crossMoment model ⊤ (1/2) 0 t s z a = crossMoment model ⊤ (1/2) 0 t s 0 a ∧
      m2 model ⊤ (1/2) 0 .Y t s z a ≤ ENNReal.ofReal (initBound * envelope t s)) ∧
    (∀ (t : ℕ) (s : PHist (t+1)) (a : Bool),
      Q model ⊤ (1/2) 0 .Y (t+1) s 0 a = resultY (t+1) ⌊first s⌋₊ ∧
      dQ model ⊤ (1/2) 0 .A (t+1) s = 1 ∧ |Q model ⊤ (1/2) 0 .A (t+1) s 0 a| ≤ 2) ∧
    LocalTailUI model ⊤ (1/2) 0 := by sorry
end DynThreshRD
