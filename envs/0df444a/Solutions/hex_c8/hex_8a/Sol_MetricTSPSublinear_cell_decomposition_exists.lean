-- Prove2me | solution 1 for MetricTSPSublinear.cell_decomposition_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:12:13.218941+00:00
-- url     : https://prove2.me/submissions/babf65b1-fa0d-4c94-bb90-273dd6cef458

import Definitions.hex_71.hex_c4.Def_MTSPR_MATH5

open scoped Classical

theorem solution {n : ℕ} {I : MTSPS8.Inst n} (Co : MTSPS8.Core I) (hm : 2 ≤ Co.m) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (G : ℕ) (hG : 0 < G) (μ' : ℝ) (hμ' : 0 < μ') :
    ∃ (Co' : MTSPS8.Core I) (emb : Fin Co.m → Fin Co'.m),
      Co'.S = Co.S ∧ Co'.N = Co.N ∧ Co'.r = Co.r ∧ Co'.θ = Co.θ ∧ MTSPS8.IsSubdiv Co.C Co'.C emb ∧
      (∀ v, Co'.q v = emb (Co.q v)) ∧ Co'.μ ≤ μ' ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (dec : Ω → MTSPS8.CellDec Co'),
        MTSPS8.PortDensity Co' dec ℓ (6 * Co.S.card / G) (8 * ℓ * Co.S.card) (4 * Co.S.card) :=
  MTSPS8.B.exists_randCells_pf Co hm ℓ hℓ G hG μ' hμ'
