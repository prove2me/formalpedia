-- Prove2me | Theorems.hex_23.hex_7e.Thm_ForgottenOrderV2_cauchy_binet_four_vectors
-- name    : ForgottenOrderV2.cauchy_binet_four_vectors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:17.52547+00:00
-- url     : https://prove2.me/theorems/237e7df4-bf62-5cec-99b6-f99ba2969142
-- title:
--   Cauchy binet four vectors: Complete `3 x 3` Cauchy-Binet frame identity (Lemma 5.1) for ALL four vectors in `Int^3`
-- statement:
--   Complete `3 x 3` Cauchy-Binet frame identity (Lemma 5.1) for ALL four vectors in `Int^3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.cauchy_binet_four_vectors` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L226-L239

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.cauchy_binet_four_vectors (v1 v2 v3 v4 : Vec3) (r c : Fin 3) :
    let M : Fin 3 → Fin 3 → Int := fun i j =>
      outerEntry v1 v1 i j + outerEntry v2 v2 i j + outerEntry v3 v3 i j + outerEntry v4 v4 i j
    outerEntry (cross v1 v2) (cross v1 v2) r c +
    outerEntry (cross v1 v3) (cross v1 v3) r c +
    outerEntry (cross v1 v4) (cross v1 v4) r c +
    outerEntry (cross v2 v3) (cross v2 v3) r c +
    outerEntry (cross v2 v4) (cross v2 v4) r c +
    outerEntry (cross v3 v4) (cross v3 v4) r c =
    cofEntry M r c := by sorry
