-- Prove2me | Theorems.hex_18.hex_a2.Thm_ssc_d1_matrix_recovery
-- name    : ssc_d1_matrix_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:51.256073+00:00
-- url     : https://prove2.me/theorems/18a200c2-d35d-5fca-b918-8a4a15f94844
-- title:
--   Recover the contraction directly from evaluations of the explicit modular matrix
-- statement:
--   Using the finite-ring deformation built from the integral shift of each port weight as the interpolation values recovers each coefficient of the input contraction, without any hypothesis on the values of an unspecified polynomial.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, deformed sample computation and tapered recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_86.hex_3d.Def_SscSampleValue

theorem ssc_d1_matrix_recovery {a M e : ℕ} (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a))
    (diag : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) (j i : ℕ) :
    Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
      (Ssc.D1.readJetResidues u M p ell mon (fun t =>
        Ssc.D1.sampleInterpolant words f ell (Ssc.D1.nodePrecision u M p t)
          (Ssc.D1.sampleValue u p ell f b slot left right t)) j i) =
      Ssc.D1.towerCoordinate (mon.map _) ell
        (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell (Finset.univ.sum (fun x => left x*right x))) j i := by sorry
