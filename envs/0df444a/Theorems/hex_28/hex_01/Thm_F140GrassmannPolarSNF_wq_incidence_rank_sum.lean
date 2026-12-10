-- Prove2me | Theorems.hex_28.hex_01.Thm_F140GrassmannPolarSNF_wq_incidence_rank_sum
-- name    : F140GrassmannPolarSNF.wq_incidence_rank_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:14:03.671783+00:00
-- url     : https://prove2.me/theorems/280170cf-ff54-5200-9d2e-8d6917839458
-- title:
--   Wq incidence rank sum: 3. W(q) incidence rank + corank balance (scaled by 2): (f+1) + g = N
-- statement:
--   3. W(q) incidence rank + corank balance (scaled by 2): (f+1) + g = N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.wq_incidence_rank_sum` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L35-L39

theorem F140GrassmannPolarSNF.wq_incidence_rank_sum (q : Int) :
    (q * (q + 1) * (q + 1) + 2) + q * (q * q + 1) = 2 * ((q + 1) * (q * q + 1)) := by sorry
