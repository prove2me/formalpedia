-- Prove2me | Theorems.hex_33.hex_f8.Thm_ExactSignedHermitianBrouwer_cert_blowup2_samples_beat_half
-- name    : ExactSignedHermitianBrouwer.cert_blowup2_samples_beat_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:46.479328+00:00
-- url     : https://prove2.me/theorems/33f8eba3-4e3d-592f-95bb-14bb482faf26
-- title:
--   Cert blowup2 samples beat half: Zero-axiom certificate for exact `2`-blowup Taylor parameters at `q = 3, 5, 7, 11`:
-- statement:
--   Zero-axiom certificate for exact `2`-blowup Taylor parameters at `q = 3, 5, 7, 11`:
--       exact excesses `63, 630, 2709, 18315`, and already at `q = 11` (`N = 2664, K = 2553`),
--       `Delta / K^(4/3) = 18315 / 2553^(4/3) > 1/2` (certified by `18315^3 * 8 > 2553^4`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.cert_blowup2_samples_beat_half` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L511-L520

theorem ExactSignedHermitianBrouwer.cert_blowup2_samples_beat_half :
    (2 * (3 ^ 3 + 1) = 56 ∧ 3 ^ 2 - 3 + 1 = 7 ∧ 56 - 7 = 49 ∧ 3 * 3 * 2 * 7 = 2 * 63) ∧
    (2 * (5 ^ 3 + 1) = 252 ∧ 5 ^ 2 - 5 + 1 = 21 ∧ 252 - 21 = 231 ∧ 3 * 5 * 4 * 21 = 2 * 630) ∧
    (2 * (7 ^ 3 + 1) = 688 ∧ 7 ^ 2 - 7 + 1 = 43 ∧ 688 - 43 = 645 ∧ 3 * 7 * 6 * 43 = 2 * 2709) ∧
    (2 * (11 ^ 3 + 1) = 2664 ∧ 11 ^ 2 - 11 + 1 = 111 ∧ 2664 - 111 = 2553 ∧ 3 * 11 * 10 * 111 = 2 * 18315) ∧
    ((18315 : Nat) ^ 3 * 8 > 2553 ^ 4) := by sorry
