-- Prove2me | Theorems.hex_2f.hex_6e.Thm_AMRangeAvoid_Characterization_Aux_lengthPoly_unary
-- name    : AMRangeAvoid.Characterization.Aux.lengthPoly_unary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:26.823193+00:00
-- url     : https://prove2.me/theorems/2f6e626f-8b00-44f3-8d1b-2f715e180877
-- title:
--   Length polynomials are computable in unary
-- statement:
--   Let $p$ be a polynomial with rational coefficients that takes natural values at natural arguments (a length polynomial). Then the map
--
--   $$x\longmapsto 1^{p(|x|)}$$
--
--   is computable in deterministic polynomial time.
--
--   This is what allows a reduction to produce objects whose size depends on the message lengths $R(|x|)$ and $W(|x|)$ of a given Arthur–Merlin verifier.
--
--   **Formalization Note** A `LengthPolynomial` bundles a polynomial over $\mathbb Q$ with its natural-valued evaluation `value`; polynomial time is `PolyTime` (Mathlib `TM2`).
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Definition 2.2, printed p.10 (PDF p.12): polynomial message lengths of an AM verifier

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem lengthPoly_unary (p : LengthPolynomial) :
    PolyTime (fun b => List.replicate (p.value b.length) true) := by sorry

end AMRangeAvoid.Characterization.Aux
