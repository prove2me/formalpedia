-- Prove2me | Theorems.hex_2f.hex_5a.Thm_NonTracialAsymmetricBsm_thm26_wf4_separator_and_glauber_2d
-- name    : NonTracialAsymmetricBsm.thm26_wf4_separator_and_glauber_2d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:17:13.687405+00:00
-- url     : https://prove2.me/theorems/2f5acaa5-1a31-580f-9ef6-e793666763b8
-- title:
--   Thm26 wf4 separator and glauber 2d: Theorem 26 (Exact Linear Separator al = 2*be + 6/5 and Global 2D Glauber Positivity):
-- statement:
--   Theorem 26 (Exact Linear Separator al = 2*be + 6/5 and Global 2D Glauber Positivity):
--       With integer homogenization D = 5*d (d > 0), alN = 2*beN + 6*d + tt (beN >= 0, tt >= 0):
--       (1) -wf4VecDetHom(2*beN + 6*d + tt, beN, 5*d) > 0 unconditionally, so
--           P_vec(al, be) >= 0 implies al < 2*be + 6/5;
--       (2) Along al = 2*be + 6/5, both S2_num (4*beN^3 + 90*beN^2*d + 384*beN*d^2 + 975*d^3 > 0)
--           and kappa_off (15*beN + 12*d > 0) are strictly positive, closing the global equivalence
--           kappa_BE^cb(G_RG(F_4; al, be)) > 0 <=> P_vec(al, be) > 0 for all 0 < be <= al;
--       (3) For Glauber weak coupling 0 < be <= al with 5*al <= 6*D and -48*al^2 + 27*al*D + 35*D^2 >= 0,
--           all positive-power be-coefficients of wf4VecDetHom(al, be, D) are strictly positive,
--           proving unconditional all-temperature positivity for all 0 < g <= g_Glauber*.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm26_wf4_separator_and_glauber_2d` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L561-L666

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm26_wf4_separator_and_glauber_2d (beN d tt : Int)
    (hbe : 0 ≤ beN) (hd : 0 < d) (htt : 0 ≤ tt) :
    wf4VecDetHom (2 * beN + 6 * d + tt) beN (5 * d) < 0 ∧
    0 < 4 * beN ^ 3 + 90 * beN ^ 2 * d + 384 * beN * d ^ 2 + 975 * d ^ 3 ∧
    (∀ alN D : Int, 0 < alN → 0 < D → 5 * alN ≤ 6 * D →
      0 < 52 * alN ^ 2 ∧
      0 < alN * (121 * D ^ 2 + 36 * alN * (3 * D - alN)) ∧
      0 < 63 * D ^ 3 + alN * (163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2)) := by sorry
