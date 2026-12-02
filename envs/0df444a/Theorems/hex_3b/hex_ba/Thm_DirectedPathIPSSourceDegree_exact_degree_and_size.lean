-- Prove2me | Theorems.hex_3b.hex_ba.Thm_DirectedPathIPSSourceDegree_exact_degree_and_size
-- name    : DirectedPathIPSSourceDegree.exact_degree_and_size
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:24:08.306299+00:00
-- url     : https://prove2.me/theorems/3bba6b31-6e09-5926-be59-74570c59cabf
-- title:
--   Exact joint source degree and efficient certificates for directed-path IPS
-- statement:
--   For every field K and every n ≥ 1, use the unsatisfiable directed-path polynomial system with n variables x₁,…,xₙ: the source unit 1−x₁, the n−1 un-squared edge axioms xᵢ(1−xᵢ₊₁), the sink unit xₙ, and all n Boolean axioms xᵢ²−xᵢ. An IPS source is an arbitrary polynomial over K in the original variables and a distinct placeholder for every listed axiom; its joint total degree is measured before substitution. Its minimum refutation source degree is exactly ceil(log₂(n+3))−1 (formalized as floor(log₂(n+2))). Moreover, one and the same degree-optimal certificate can be computed by binary addition/multiplication gates with Θ(n) gates and Θ(log n) depth as n grows. The theorem is limited to this fixed chain encoding; it does not claim a general CNF or VP-IPS bound.
-- source:
--   P06 candidate events P06:148, P06:136 and P06:138; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_b9.hex_27.Def_T69P06DirectedPathDegree

theorem DirectedPathIPSSourceDegree.exact_degree_and_size : DirectedPathIPSSourceDegree.MainTheorem := by sorry
