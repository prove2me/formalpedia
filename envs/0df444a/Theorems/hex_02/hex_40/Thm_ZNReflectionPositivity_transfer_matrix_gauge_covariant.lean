-- Prove2me | Theorems.hex_02.hex_40.Thm_ZNReflectionPositivity_transfer_matrix_gauge_covariant
-- name    : ZNReflectionPositivity.transfer_matrix_gauge_covariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:43.920753+00:00
-- url     : https://prove2.me/theorems/0240e1b5-f800-5a40-aa39-57378a804b3f
-- title:
--   Transfer matrix gauge covariant (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.transfer_matrix_gauge_covariant` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L315-L319

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.transfer_matrix_gauge_covariant (n : Nat) (D : Fin n → Int) (K : Fin n → Fin n → Int)
    (act : Fin n → Fin n)
    (hD : ∀ x, D (act x) = D x) (hK : ∀ x y, K (act x) (act y) = K x y) (x y : Fin n) :
    D (act x) * K (act x) (act y) * D (act y) = D x * K x y * D y := by sorry
