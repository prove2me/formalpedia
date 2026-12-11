-- Prove2me | Theorems.hex_04.hex_82.Thm_NevoPeevaHallEngine_globalMin_inter_and_lowLevel_contraction
-- name    : NevoPeevaHallEngine.globalMin_inter_and_lowLevel_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:53:57.994506+00:00
-- url     : https://prove2.me/theorems/0482aefc-8dfe-575a-af4c-98a6f5b59c59
-- title:
--   Global Min inter and low Level contraction: Theorem 2.3: For every finite simple graph `G` and weights `a`, intersecting with any global
-- statement:
--   Theorem 2.3: For every finite simple graph `G` and weights `a`, intersecting with any global
--       minimizer `K0` never increases Hall defect (`L_G(Z ∩ K0) ≤ L_G(Z)`), and the intersection and
--       join of two global minimizers are both global minimizers.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.globalMin_inter_and_lowLevel_contraction` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L489-L505

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.globalMin_inter_and_lowLevel_contraction {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (K0 Z : Fin n → Bool) (μ : Int)
    (hK0 : IsGlobalMinimizer G a K0 μ) (hZ : IsIndep G Z) :
    IsIndep G (indepMeet Z K0) ∧
    hallDefect G a (indepMeet Z K0) ≤ hallDefect G a Z ∧
    (hallDefect G a Z = μ →
      IsGlobalMinimizer G a (indepMeet Z K0) μ ∧ IsGlobalMinimizer G a (indepJoin G Z K0) μ) := by sorry
