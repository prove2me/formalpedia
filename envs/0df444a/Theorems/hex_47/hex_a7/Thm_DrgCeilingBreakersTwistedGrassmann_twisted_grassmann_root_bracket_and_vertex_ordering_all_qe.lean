-- Prove2me | Theorems.hex_47.hex_a7.Thm_DrgCeilingBreakersTwistedGrassmann_twisted_grassmann_root_bracket_and_vertex_ordering_all_qe
-- name    : DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_root_bracket_and_vertex_ordering_all_qe
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:26:21.71995+00:00
-- url     : https://prove2.me/theorems/47a764fa-0700-5aa6-a3b3-2381e42fee50
-- title:
--   Twisted grassmann root bracket and vertex ordering all qe
-- statement:
--   ============================================================================ THEOREM 13: All-(q, e) Root Bracket & Parabola Vertex Ordering ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_root_bracket_and_vertex_ordering_all_qe` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L389-L442

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_root_bracket_and_vertex_ordering_all_qe (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let a1 := q * q * A + q * A - 1
    let x_big := q * q * A - 1
    let x_mid := q * A - 1
    let x0_num := 2 * q * q * A - q - 2 -- represents 2 * x_0 where x_0 = q^2*A - (q+2)/2
    -- 1. Vertex a1/2 < x_0 < x_+(q,e) < x_big (cleared by factor 2):
    a1 < x0_num ∧
    x0_num < 2 * x_big ∧
    -- 2. Distance from vertex: (x_big - a1/2) < (a1/2 - x_mid), so x_+(q,e) is strictly closer
    --    to the parabola vertex than x_mid = q*A - 1 (and hence all smaller rational eigenvalues)!
    (2 * x_big - a1) < (a1 - 2 * x_mid) ∧
    -- 3. Sign change of P_{q,e} at x_0 = (2*q^2*A - q - 2)/2 and x_big = q^2*A - 1 (cleared by 4):
    4 * twistedGaloisPoly q A x_big > 0 ∧
    (x0_num * x0_num - 2 * (q * q * A - q - 2) * x0_num - 4 * (q * q * q * A - q - 1)) < 0 := by sorry
