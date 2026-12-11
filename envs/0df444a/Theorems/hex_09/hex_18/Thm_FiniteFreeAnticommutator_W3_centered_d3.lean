-- Prove2me | Theorems.hex_09.hex_18.Thm_FiniteFreeAnticommutator_W3_centered_d3
-- name    : FiniteFreeAnticommutator.W3_centered_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:34:54.856762+00:00
-- url     : https://prove2.me/theorems/09182c9b-9f1e-5103-be7c-98fae784b52b
-- title:
--   W3 centered d3: Theorem 2.1(b): Exact centered decomposition of the cubic Weingarten invariant
-- statement:
--   Theorem 2.1(b): Exact centered decomposition of the cubic Weingarten invariant
--       `W_3(A) = s1 s2 - 9 s3 = 3 * (mu * p2(A0) - p3(A0))` at `d = 3`,
--       where `a_i = mu + x_i` with `x1 + x2 + x3 = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.W3_centered_d3` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L68-L81

theorem FiniteFreeAnticommutator.W3_centered_d3 (mu x1 x2 x3 : Int) (hsum : x1 + x2 + x3 = 0) :
    let a1 := mu + x1
    let a2 := mu + x2
    let a3 := mu + x3
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    let s3 := a1 * a2 * a3
    let p2 := x1 * x1 + x2 * x2 + x3 * x3
    let p3 := x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3
    s1 * s2 - 9 * s3 = 3 * (mu * p2 - p3) := by sorry
