-- Prove2me | Theorems.hex_46.hex_df.Thm_MagneticSquareEnergy_thm4_kn_rigidity_cauchy_schwarz_shell
-- name    : MagneticSquareEnergy.thm4_kn_rigidity_cauchy_schwarz_shell
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:34:15.258949+00:00
-- url     : https://prove2.me/theorems/46df3fd9-0e7e-5021-9594-3bbf3f378cb2
-- title:
--   Thm4 kn rigidity cauchy schwarz shell: Theorem 4 (Exact `K_n` Square-Energy Rigidity Shell)
-- statement:
--   Theorem 4 (Exact `K_n` Square-Energy Rigidity Shell).
--     If `sp + sm = n * (n - 1)` and `sm = n - 1`, then `sp = (n - 1)^2` and `(n - 1) * sm = sp`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm4_kn_rigidity_cauchy_schwarz_shell` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L145-L155

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm4_kn_rigidity_cauchy_schwarz_shell (n sp sm : Int)
    (hsum : sp + sm = n * (n - 1)) (hsm : sm = n - 1) :
    sp = (n - 1) * (n - 1) ∧ (n - 1) * sm = sp := by sorry
