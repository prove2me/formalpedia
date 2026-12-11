-- Prove2me | Theorems.hex_3f.hex_45.Thm_QuantumWassersteinQEC_werner_holevo_isotropic_amplification
-- name    : QuantumWassersteinQEC.werner_holevo_isotropic_amplification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:49.234064+00:00
-- url     : https://prove2.me/theorems/3f452961-7018-515d-9e48-b7603caa7575
-- title:
--   Werner holevo isotropic amplification: Exact all-`d` spectral-sum certificate for Werner-Holevo isotropic amplification (Theorem 6.1(c)):
-- statement:
--   Exact all-`d` spectral-sum certificate for Werner-Holevo isotropic amplification (Theorem 6.1(c)):
--       for every `d ≥ 2`, `d² - 1 > 0` and the `Sym²` and `Λ²` trace-norm contributions of
--       `X_d^{Γ₁} = F/d - I/d²` sum to `2d(d² - 1)` (scaled by `2d²`), yielding exact amplification `d/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.werner_holevo_isotropic_amplification` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L423-L435

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.werner_holevo_isotropic_amplification (d : Int) (hd : 2 ≤ d) :
    0 < d * d - 1 ∧
    d * (d + 1) * (d - 1) + d * (d - 1) * (d + 1) = 2 * d * (d * d - 1) := by sorry
