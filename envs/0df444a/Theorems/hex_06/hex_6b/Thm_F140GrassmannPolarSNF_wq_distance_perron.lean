-- Prove2me | Theorems.hex_06.hex_6b.Thm_F140GrassmannPolarSNF_wq_distance_perron
-- name    : F140GrassmannPolarSNF.wq_distance_perron
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:13:03.639868+00:00
-- url     : https://prove2.me/theorems/066bde99-3779-5695-a9a8-b9de2e8e22fb
-- title:
--   Wq distance perron: 7. W(q) Perron distance eigenvalue identity: 2*N - 2 - q(q+1) = 2q^3 + q^2 + q
-- statement:
--   7. W(q) Perron distance eigenvalue identity: 2*N - 2 - q(q+1) = 2q^3 + q^2 + q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.wq_distance_perron` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L65-L72

theorem F140GrassmannPolarSNF.wq_distance_perron (q : Int) :
    2 * ((q + 1) * (q * q + 1)) - 2 - q * (q + 1) = 2 * (q * (q * q)) + q * q + q := by sorry
