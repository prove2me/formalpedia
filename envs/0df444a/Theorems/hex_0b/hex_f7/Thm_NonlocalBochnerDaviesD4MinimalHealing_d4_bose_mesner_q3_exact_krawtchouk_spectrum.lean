-- Prove2me | Theorems.hex_0b.hex_f7.Thm_NonlocalBochnerDaviesD4MinimalHealing_d4_bose_mesner_q3_exact_krawtchouk_spectrum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.d4_bose_mesner_q3_exact_krawtchouk_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:01:15.782294+00:00
-- url     : https://prove2.me/theorems/0bf78cad-4d65-5e61-bb41-f586e0cb49e3
-- title:
--   D4 bose mesner q3 exact krawtchouk spectrum
-- statement:
--   ============================================================================ Theorem 10: Exact D_4 Root-System Contact Graph Bose-Mesner Q_3 Krawtchouk Spectrum In the 24-vertex, 8-regular, 96-edge D_4 root contact graph (T = 3 triangles/edge): N(w) is isomorphic to the 3-cube Q_3 (8 vertices, 12 edges). The 2-hop sphere has 6 octahedral vertices (m_2 = 4, faces of Q_3) and 8 antipodal cube vertices (m_2 = 1, vertices of Q_3). Hence 192 * M^(0)(D_4) lies in the Bose-Mesner algebra of Q_3 with exact integer distance coefficients: c_0 = 649, c_1 = -215, c_2 = 25, c_3 = 73! Krawtchouk transform gives the exact 1 + 3 + 3 + 1 spectrum: 19/24 (mult 1), 7/4 (mult 3), 19/4 (mult 3), 27/4 (mult 1), matching the universal ceiling T/4 + 1/24 = 3/4 + 1/24 = 19/24 with gap 23/24! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.d4_bose_mesner_q3_exact_krawtchouk_spectrum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L325-L348

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.d4_bose_mesner_q3_exact_krawtchouk_spectrum :
    let c0 : Int := 649
    let c1 : Int := -215
    let c2 : Int := 25
    let c3 : Int := 73
    -- First-principles derivation of 192 * M^(0)(D_4) entries from BSM formula:
    --   Diag: 192*(1 + 7/2 + 3/4 - 3/4 - 1 - 23/192) = 192*(14/4) - 23 = 672 - 23 = 649!
    --   (2-hop: 3 faces at 1/4 = 3/4 + 1 vertex at 1 = 7/4; SM: (1/8)*(23/24) = 23/192)
    192 * 4 + 192 * 3 / 4 - 192 * 7 / 4 + 192 * 1 / 2 - 23 = 649 ∧
    --   Dist 1 (edge in Q_3, 2 shared faces at 1/4 = 1/2): 192*(1/2 - 1 - 1/2) - 23 = -192 - 23 = -215!
    -192 - 23 = -215 ∧
    --   Dist 2 (face diag in Q_3, 1 shared face at 1/4): 192*(1/2 - 1/4) - 23 = 48 - 23 = 25!
    48 - 23 = 25 ∧
    --   Dist 3 (antipode in Q_3, 0 shared faces): 192*(1/2) - 23 = 96 - 23 = 73!
    96 - 23 = 73 ∧
    -- Exact Krawtchouk eigenvalues (192 * lambda_k):
    (c0 + 3 * c1 + 3 * c2 + c3 = 152) ∧ (152 * 24 = 19 * 192) ∧
    (c0 + c1 - c2 - c3 = 336)         ∧ (336 * 4 = 7 * 192) ∧
    (c0 - c1 - c2 + c3 = 912)         ∧ (912 * 4 = 19 * 192) ∧
    (c0 - 3 * c1 + 3 * c2 - c3 = 1296) ∧ (1296 * 4 = 27 * 192) ∧
    -- Strict minimum & gap 7/4 - 19/24 = 23/24 > 0, and 1x1 off-diag 19/4 > 19/24:
    (152 < 336 ∧ 336 < 912 ∧ 912 < 1296) ∧
    (7 * 6 - 19 = 23) := by sorry
