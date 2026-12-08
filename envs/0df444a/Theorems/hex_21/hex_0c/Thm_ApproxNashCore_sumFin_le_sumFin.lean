-- Prove2me | Theorems.hex_21.hex_0c.Thm_ApproxNashCore_sumFin_le_sumFin
-- name    : ApproxNashCore.sumFin_le_sumFin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:03:31.9179+00:00
-- url     : https://prove2.me/theorems/210c8a72-438b-5769-8e47-64567ce53db9
-- title:
--   Sum Fin le sum Fin (ARR-2026-5N6JS427YN8X7R1F)
-- statement:
--   Formalized theorem `ApproxNashCore.sumFin_le_sumFin` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria** (`ARR-2026-5N6JS427YN8X7R1F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L16-L24

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.sumFin_le_sumFin {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by sorry
