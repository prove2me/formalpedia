-- Prove2me | Theorems.hex_44.hex_7f.Thm_ssc_d1_fiber_coefficient
-- name    : ssc_d1_fiber_coefficient
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:39.946989+00:00
-- url     : https://prove2.me/theorems/447fe4bb-1037-52fb-8aad-d03b199f420a
-- title:
--   Coefficient factorization by packet owner
-- statement:
--   A product of packet polynomials uses disjoint fibers of a common variable type. Its coefficient at any global exponent is the product of the local coefficients at the restrictions of that same exponent.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, the child networks. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_88.hex_f0.Def_SscPacketEntry

theorem ssc_d1_fiber_coefficient {R K Z : Type} [CommSemiring R] [Fintype K] [Fintype Z] [DecidableEq K]
    (key : Z → K) (P : ∀ k : K, MvPolynomial {z : Z // key z=k} R) (d : Z →₀ ℕ) :
    (∏ k : K, MvPolynomial.rename Subtype.val (P k)).coeff d =
      ∏ k : K, (P k).coeff (Finsupp.equivFunOnFinite.symm (fun z => d z.val)) := by sorry
