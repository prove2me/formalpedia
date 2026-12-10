-- Prove2me | Theorems.hex_27.hex_6c.Thm_F140GrassmannPolarSNF_w3_q43_exact_check
-- name    : F140GrassmannPolarSNF.w3_q43_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:13:15.535948+00:00
-- url     : https://prove2.me/theorems/276c39d7-f0d1-56e9-9bcc-6947aa75c2af
-- title:
--   W3 q43 exact check: 9. Concrete W(3) vs Q(4,3) parameters: N=40, g=15, delta_3=6, s_top=160
-- statement:
--   9. Concrete W(3) vs Q(4,3) parameters: N=40, g=15, delta_3=6, s_top=160.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.w3_q43_exact_check` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L84-L88

theorem F140GrassmannPolarSNF.w3_q43_exact_check :
    (3 + 1) * (3 * 3 + 1) = 40 ∧
    (3 * (3 - 1) * (3 - 1) : Int) / 2 = 6 ∧
    (3 * 3 + 1) * (3 + 1) * (3 + 1) = 160 := by sorry
