-- Prove2me | Theorems.hex_1a.hex_58.Thm_DrgCeilingBreakersTwistedGrassmann_latin_square_parabola_low_n_saturation
-- name    : DrgCeilingBreakersTwistedGrassmann.latin_square_parabola_low_n_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:25:51.438534+00:00
-- url     : https://prove2.me/theorems/1a58d6c1-3dca-5c46-a49d-2a5016c76b84
-- title:
--   Latin square parabola low n saturation
-- statement:
--   ============================================================================ THEOREM 5: Latin Square Graphs L_g(n) — Concave Parabola Low-n Regime (g+1 <= n <= g^2-3g+2) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.latin_square_parabola_low_n_saturation` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L117-L180

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.latin_square_parabola_low_n_saturation (g n : Int)
    (hg : g ≥ 2) (hn_lo : n ≥ g + 1) (hn_hi : n ≤ g * g - 3 * g + 2) :
    let v := n * n
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by sorry
