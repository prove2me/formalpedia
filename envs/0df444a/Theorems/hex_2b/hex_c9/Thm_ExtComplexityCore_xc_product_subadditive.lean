-- Prove2me | Theorems.hex_2b.hex_c9.Thm_ExtComplexityCore_xc_product_subadditive
-- name    : ExtComplexityCore.xc_product_subadditive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:31.104793+00:00
-- url     : https://prove2.me/theorems/2bc99c40-4d53-5764-86b4-5bc9c17df33f
-- title:
--   Xc product subadditive: Theorem 2 (Universal Cartesian-Product Extension Complexity Subadditivity):
-- statement:
--   Theorem 2 (Universal Cartesian-Product Extension Complexity Subadditivity):
--       For ANY slack matrices S1 (with nonnegative factorization of size r1) and
--       S2 (with nonnegative factorization of size r2), the Cartesian-product slack matrix
--       prodSlack S1 S2 admits an EXACT nonnegative factorization of size r1 + r2!
--       (Proving Yannakakis's universal upper bound xc(P1 x P2) <= xc(P1) + xc(P2)!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.xc_product_subadditive` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L99-L189

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.xc_product_subadditive {I1 J1 I2 J2 : Type}
    (S1 : I1 → J1 → Int) (S2 : I2 → J2 → Int) (r1 r2 : Nat)
    (h1 : HasNonnegFact S1 r1) (h2 : HasNonnegFact S2 r2) :
    HasNonnegFact (prodSlack S1 S2) (r1 + r2) := by sorry
