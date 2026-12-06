-- Prove2me | Theorems.hex_07.hex_44.Thm_ssc_d1_hermite_recover
-- name    : ssc_d1_hermite_recover
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:24.670695+00:00
-- url     : https://prove2.me/theorems/0744d205-1b18-5454-928f-8c41966e33e9
-- title:
--   Exact tapered Hermite reconstruction by a finite geometric inverse at each node
-- statement:
--   For any bounded-degree polynomial over a commutative ring, reconstruct it explicitly from jet representatives at nodes with pairwise unit differences and arbitrary multiplicities. Normalize each product over the other nodes and invert it locally by a finite geometric sum, then sum the resulting terms. This proves the exact interpolation part of the recovery lemma and allows coefficient rings with zero divisors.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, exact interpolation in the proof of tapered recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_60.Def_SscHermite

theorem ssc_d1_hermite_recover {R : Type} [CommRing R] [Nontrivial R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) (F : Polynomial R) (jets : R → Polynomial R)
    (units : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → IsUnit (a-b))
    (degree : F.natDegree < nodes.sum order)
    (data : ∀ t ∈ nodes, Ssc.D1.jetMod t (order t) ∣ jets t - F) :
    Ssc.D1.fromJets nodes order jets = F := by sorry
