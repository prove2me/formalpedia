-- Prove2me | Theorems.hex_2d.hex_ac.Thm_QDeformedDiscreteRicci_amply_regular_const_eig
-- name    : QDeformedDiscreteRicci.amply_regular_const_eig
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:05:07.681131+00:00
-- url     : https://prove2.me/theorems/2dacae14-0118-54ac-a213-afb9eabea70e
-- title:
--   Amply regular const eig: (2) Universal constant-vector eigenvalue of 2S on N_1(x):
-- statement:
--   (2) Universal constant-vector eigenvalue of 2S on N_1(x):
--       2*(2S*1) = (2k + a_1) - 4*a_1 + 2*k - 4*b_1 = 4 + a_1
--       whenever b_1 = k - 1 - a_1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.amply_regular_const_eig` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L83-L88

theorem QDeformedDiscreteRicci.amply_regular_const_eig (k a1 b1 : Int) (hb : b1 = k - 1 - a1) :
    (2 * k + a1) - 4 * a1 + 2 * k - 4 * b1 = 4 + a1 := by sorry
