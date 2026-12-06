-- Prove2me | Theorems.hex_3d.hex_19.Thm_ssc_d1_recursive_internal
-- name    : ssc_d1_recursive_internal
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.354385+00:00
-- url     : https://prove2.me/theorems/3d1920ff-dd3c-47ef-96cc-19c08ff9a61c
-- title:
--   Interpolation returns the correct finite-ring answer from all smaller recursive calls
-- statement:
--   Restoring every coordinate from the computed recursive samples and assembling the normal representative returns the full parent ring element, including both quotient variables.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, correctness of an internal call. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b1.hex_0d.Def_SscRecursion

theorem ssc_d1_recursive_internal {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell p : ℕ) (hell : 0<ell) (hp : 0<p) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (P : Ssc.D1.CallPlacement G)
    (enough : G.edges*(2*2^P.a-1)<2^f.natDegree)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell), H.edges<G.edges → (v : ℕ) → Ssc.D1.modularTower f ell v)
    (correct : ∀ H smaller v, child H smaller v=Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell H.value) :
    P.recover mon p child=Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell G.value := by sorry
