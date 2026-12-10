-- Prove2me | Theorems.hex_1e.hex_d2.Thm_F140GrassmannPolarSNF_dual_q4q_split_identity
-- name    : F140GrassmannPolarSNF.dual_q4q_split_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:12:57.960678+00:00
-- url     : https://prove2.me/theorems/1ed25177-cae9-5cf9-8b10-4ef1e4cf4dc7
-- title:
--   Dual q4q split identity: 4. Non-isomorphic dual Q(4,q) splitting balance (scaled by 2): 2*delta_q = 2*g - 2*q^2 = q*(q-1)^2
-- statement:
--   4. Non-isomorphic dual Q(4,q) splitting balance (scaled by 2): 2*delta_q = 2*g - 2*q^2 = q*(q-1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.dual_q4q_split_identity` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L41-L50

theorem F140GrassmannPolarSNF.dual_q4q_split_identity (q : Int) :
    q * (q * q + 1) - 2 * (q * q) = q * (q - 1) * (q - 1) := by sorry
