-- Prove2me | Theorems.hex_18.hex_68.Thm_OV96_n4_indefinite_symmetric_minor_squares
-- name    : OV96.n4_indefinite_symmetric_minor_squares
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:52.940009+00:00
-- url     : https://prove2.me/theorems/1868249d-f6c8-55bd-a476-9dd35e008714
-- title:
--   N4 indefinite symmetric minor squares: Exact S_4 character identity for d_{(2,2)} - d_{(2,1,1)} + det = [0, 0, 4, 0, -2],
-- statement:
--   Exact S_4 character identity for d_{(2,2)} - d_{(2,1,1)} + det = [0, 0, 4, 0, -2],
--       and universal 6-variable real-symmetric 2x2 off-diagonal minor-square identity:
--       4(a^2 f^2 + b^2 e^2 + c^2 d^2) - 4(acdf + abef + bcde) =
--         2((af - cd)^2 + (af - be)^2 + (be - cd)^2) >= 0 (valid even for INDEFINITE symmetric matrices!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.n4_indefinite_symmetric_minor_squares` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L319-L349

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.n4_indefinite_symmetric_minor_squares (a b c d e f : Int) :
    -- S_4 classes: (1^4), (2,1^2), (2^2), (3,1), (4)
    (List.zipWith (· + ·) (List.zipWith (· - ·) [2, 0, 2, -1, 0] [3, -1, -1, 0, 1]) [1, -1, 1, 1, -1] =
      [0, 0, 4, 0, -2]) ∧
    (4 * (a * f * (a * f) + b * e * (b * e) + c * d * (c * d))
      - 4 * (a * f * (c * d) + a * f * (b * e) + b * e * (c * d)) =
      2 * ((a * f - c * d) * (a * f - c * d)
        + (a * f - b * e) * (a * f - b * e)
        + (b * e - c * d) * (b * e - c * d))) ∧
    (0 ≤ 4 * (a * f * (a * f) + b * e * (b * e) + c * d * (c * d))
      - 4 * (a * f * (c * d) + a * f * (b * e) + b * e * (c * d))) := by sorry
