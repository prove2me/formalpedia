-- Prove2me | Theorems.hex_38.hex_5b.Thm_RSC_poly_dec
-- name    : RSC.poly_dec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:55:12.972587+00:00
-- url     : https://prove2.me/theorems/385bee8a-4ba2-5b67-8c06-d4734934516f
-- title:
--   The uniform capacity list decoder runs in polynomial time on (input, fuel)
-- statement:
--   The list-level decoder $\mathrm{dec}$ of the uniform Reed–Solomon capacity decoder (definition `RSCCap_Defs`) is computable in polynomial time by a Boolean-stack machine.
--
--   The decoder takes a pair $(w,\mathrm{pad})$, where $w$ is the unary-coded decoding instance (field tables, $k$, $n$, $A$, evaluation points, received word) and $\mathrm{pad}$ is a unary fuel word, and returns a flag together with an output word. The statement is
--   $$\mathrm{dec}\in\mathsf{Poly},$$
--   that is, there is a machine of the Boolean-stack framework computing $\mathrm{dec}$ (with the framework's standard codings of pairs, lists, Booleans and units) in time polynomial in the length of the coded input.
--
--   All enumerations performed by $\mathrm{dec}$ (parameter search, monomials, Gaussian elimination, the quadratic extension tables, Hensel lifting and brute force) are guarded by the fuel, which is why the running time is polynomial in $|w|+|\mathrm{pad}|$; together with a doubling loop on the fuel this yields the running time $q^{O(1)}$ of the capacity decoder.
--
--   **Formalization Note** `Poly` is the polynomial-time predicate `OAI.MetricKMedian.Binary.Automatic.Poly` of the published Boolean-stack machine framework.
-- source:
--   Submission #495 (Reed–Solomon codes at capacity), Theorem 1.1 p.2 (running time); algorithm of Sections 3–5

import Definitions.hex_56.hex_7c.Def_RSCCap_Defs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace RSC
theorem poly_dec : Poly dec := by sorry
end RSC
