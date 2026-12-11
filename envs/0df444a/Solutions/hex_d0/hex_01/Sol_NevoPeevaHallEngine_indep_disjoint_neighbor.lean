-- Prove2me | solution 1 for NevoPeevaHallEngine.indep_disjoint_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:55:18.865046+00:00
-- url     : https://prove2.me/submissions/d6bd52ed-b692-42f7-a173-78330cc6f6b5

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool)
    (hX : IsIndep G X) (v : Fin n) (hv : X v = true) : neighbor G X v = false := by
  rw [neighbor_eq_false_iff]
  intro u hXu
  exact hX u v hXu hv
