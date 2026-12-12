-- Prove2me | Theorems.hex_43.hex_72.Thm_IntervalOrderBalance_iv_down_subset
-- name    : IntervalOrderBalance.iv_down_subset
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:16:42.43133+00:00
-- url     : https://prove2.me/theorems/43724812-c622-5c53-a080-fe20b1fb1cb1
-- title:
--   Iv down subset: Down-set inclusion under left-endpoint ordering: a.1 <= b.1 implies D(a) subset D(b)
-- statement:
--   Down-set inclusion under left-endpoint ordering: a.1 <= b.1 implies D(a) subset D(b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.iv_down_subset` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L36-L39

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.iv_down_subset {a b z : Int × Int} (hl : a.1 ≤ b.1) (hza : ivLt z a) :
    ivLt z b := by sorry
