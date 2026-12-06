-- Prove2me | Theorems.hex_37.hex_0f.Thm_ssc_d1_call_interpolation
-- name    : ssc_d1_call_interpolation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.167504+00:00
-- url     : https://prove2.me/theorems/370ff6c5-8d79-55e7-9aa6-06d422b7e960
-- title:
--   One contraction call recovers the original residue from finite point evaluations
-- statement:
--   For the actual deformed port contraction, evaluations at sufficiently many binary interpolation points at each active node determine the input contraction. The proof interpolates over the truncated finite rings, reads coordinate residues at their individual precisions and reconstructs the original modular answer.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4, combining D.4 and D.5 with finite-ring interpolation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f0.hex_38.Def_SscCallRecovery

theorem ssc_d1_call_interpolation {a M e : ℕ} (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e)
    (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a))
    (diag : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) :
    let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
    let toMod := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
    let F := Ssc.D1.callPolynomial b slot (toQ ∘ left) (toQ ∘ right)
    let precision := Ssc.D1.nodePrecision u M p
    let active := (Finset.univ.erase 0).filter (fun t : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel t))
    ∃ localJets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ t, (localJets t).map toQ=F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
        Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ _))) ∧
      ∀ values : ∀ t, Ssc.D1.modularTower f ell (precision t) → Ssc.D1.modularTower f ell (precision t),
      (∀ t ∈ active, ∀ w ∈ words, let z:=Ssc.D1.samplePoint f ell (precision t) w
        values t z = ((localJets t).map (toMod (precision t))).eval z) →
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
        (Ssc.D1.readJetResidues u M p ell mon
          (fun t => Ssc.D1.sampleInterpolant words f ell (precision t) (values t)) j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell
          (toMod p (Finset.univ.sum (fun x => left x*right x))) j i := by sorry
