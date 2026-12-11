-- Prove2me | Theorems.hex_38.hex_af.Thm_NonAbelianADERicciChasms_ade_dn_reflection_chasm
-- name    : NonAbelianADERicciChasms.ade_dn_reflection_chasm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:44:25.055183+00:00
-- url     : https://prove2.me/theorems/38af0c6f-1b54-57cc-9169-06e06e735c73
-- title:
--   Ade dn reflection chasm: D_{n+2} (binary dihedral 2D_n / D_n, n >= 3, faithful in SO(3)):
-- statement:
--   D_{n+2} (binary dihedral 2D_n / D_n, n >= 3, faithful in SO(3)):
--       unbounded reflection ratio n/2 > 1 for all n >= 3, and 2-reflection w_3 = 0
--       with eigenvalues 2*(1 - cos(pi/n)) = 4*sin^2(pi/(2n)), 2*(1 + cos(pi/n)), 4
--       (at n = 3: (1, 3, 4); at n = 4: (2 - sqrt(2), 2 + sqrt(2), 4)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianADERicciChasms.ade_dn_reflection_chasm` from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L81-L87

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.ade_dn_reflection_chasm (n : Int) (hn : 3 ≤ n) :
    2 < n := by sorry
