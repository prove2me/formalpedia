-- Prove2me | Theorems.hex_1b.hex_ef.Thm_OV96_equicorr_exact_equality_all_n
-- name    : OV96.equicorr_exact_equality_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:17.233692+00:00
-- url     : https://prove2.me/theorems/1bef4eed-c3fb-5e83-9dda-a8838ac24b72
-- title:
--   Equicorr exact equality all n: Exact equality check on the equicorrelated projection Y = n I_n - J_n:
-- statement:
--   Exact equality check on the equicorrelated projection Y = n I_n - J_n:
--       For every n >= 3, Phi_3(Y) / C(n-1, 2) = (2(n-1)/n) * Phi_2(Y) / (n-1),
--       verified in exact integer form:
--       On I_n - (1/n) J_n (scaled by n^n):
--       F_1 = (n-1) n^{n-2}, F_2 = (n-2)(n-1) n^{n-2}, 2*sum |Y_{ij}|^2 det = 2(n-1) n^{n-3},
--       so Phi_3 = (n-1)^2 (n-2) n^{n-3} and Phi_2 = (n-1) n^{n-2}, giving
--       n * Phi_3 = (n-1)(n-2) * Phi_2 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.equicorr_exact_equality_all_n` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L537-L576

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.equicorr_exact_equality_all_n (n : Int) :
    -- With common factor n^{n-3} factored out:
    -- F_1 = (n - 1) * n, F_2 = (n - 2) * (n - 1) * n, extra = 2 * (n - 1)
    let f1 := (n - 1) * n
    let f2 := (n - 2) * (n - 1) * n
    let extra := 2 * (n - 1)
    let phi3 := f2 - f1 + extra
    (phi3 = (n - 1) * (n - 1) * (n - 2)) ∧
    (n * phi3 = (n - 1) * (n - 2) * f1) := by sorry
