-- Prove2me | Theorems.hex_01.hex_02.Thm_QuantumThermomajorization_catalytic_ceiling_strictly_below_R_and_invC
-- name    : QuantumThermomajorization.catalytic_ceiling_strictly_below_R_and_invC
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:17.792126+00:00
-- url     : https://prove2.me/theorems/010257c6-de95-5a8c-8667-061847d663d0
-- title:
--   Catalytic ceiling strictly below R and inv C: Theorem 2 (Thm 2.1a): Double strict dominance of the exact supporting-tangent
-- statement:
--   Theorem 2 (Thm 2.1a): Double strict dominance of the exact supporting-tangent
--       ceiling (R - C_*)/(1 + C_*(R - 2)) strictly below BOTH R = exp(D_inf) AND 1/C_*
--       whenever R > 1 (rd < rn) and 0 < C_* < 1 (0 < cn < cd).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.catalytic_ceiling_strictly_below_R_and_invC` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L60-L79

theorem QuantumThermomajorization.catalytic_ceiling_strictly_below_R_and_invC (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn < cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    let N := rn * cd - cn * rd
    -- Strict gap below R = rn/rd: rn*D - rd*N = cn*(rn - rd)^2 > 0
    rn * D - rd * N = cn * ((rn - rd) * (rn - rd)) ∧
    rd * N < rn * D ∧
    -- Strict gap below 1/C_* = cd/cn: cd*D - cn*N = rd*(cd - cn)^2 > 0
    cd * D - cn * N = rd * ((cd - cn) * (cd - cn)) ∧
    cn * N < cd * D := by sorry
