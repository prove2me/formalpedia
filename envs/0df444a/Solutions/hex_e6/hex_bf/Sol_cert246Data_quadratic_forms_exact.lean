-- Prove2me | solution 1 for cert246Data.quadratic_forms_exact
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:44:44.559886+00:00
-- url     : https://prove2.me/submissions/2611607d-86d4-41dc-b13d-e0f2a077f0f7

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Theorems.hex_cf.hex_d4.Thm_cert246Data_factorial_moment_pairs_50
open PrimeGaps PrimeGaps.Gap246
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/- PrimeGapsCert.Gap246.Certificate.MomentSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Bridge from the triangular moment result to the lightweight certificate interface -/


namespace PrimeGaps.Gap246

/-- A sound triangular result table gives the two mathematical moments for every ordered
signature pair. -/
theorem certPairValue_sound
    (hpairs : ∀ t < 272, ∀ s ≤ t,
      cert246Data.treeAt 7 127 512 (2 ^ 512 - 1) cert246Data.pairT
          (cert246Data.triIdx s t) =
        facMomentNat 49 (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t) +
          (facMomentNat 50 (sigOf cert246Data.sigEnc s)
            (sigOf cert246Data.sigEnc t)).shiftLeft 256)
    (pair : Fin (272 * 272)) :
    certPairValue pair =
      facMomentNat 49 (sigOf cert246Data.sigEnc pair.divNat)
          (sigOf cert246Data.sigEnc pair.modNat) +
        (facMomentNat 50 (sigOf cert246Data.sigEnc pair.divNat)
          (sigOf cert246Data.sigEnc pair.modNat)).shiftLeft 256 := by
  by_cases horder : pair.divNat ≤ pair.modNat
  · simpa only [certPairValue] using hpairs pair.modNat pair.modNat.isLt pair.divNat horder
  · have h := hpairs pair.divNat pair.divNat.isLt pair.modNat (le_of_not_ge horder)
    rw [triIdx_comm, facMomentNat_comm 49, facMomentNat_comm 50] at h
    simpa only [certPairValue] using h

/-- Sound reconstructed pair values agree with the direct packed-pair specification. -/
theorem prePairValue_eq_direct
    (hpairs : ∀ t < 272, ∀ s ≤ t,
      cert246Data.treeAt 7 127 512 (2 ^ 512 - 1) cert246Data.pairT
          (cert246Data.triIdx s t) =
        facMomentNat 49 (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t) +
          (facMomentNat 50 (sigOf cert246Data.sigEnc s)
            (sigOf cert246Data.sigEnc t)).shiftLeft 256) :
    ∀ pair, preEpsWitnessInt.pairValue pair = preEpsWitnessInt.directPairValue pair := by
  change ∀ pair : Fin (272 * 272), certPairValue pair =
    let moments := facMomentDirectPair 50 49 (certSig pair.divNat) (certSig pair.modNat)
    2 ^ 256 * moments.1 + moments.2
  intro pair
  rw [certPairValue_sound hpairs,
    facMomentDirectPair_eq 50 49 (certSig pair.divNat) (certSig pair.modNat)
      (certSig_zeroFree pair.divNat pair.divNat.isLt)
      (certSig_zeroFree pair.modNat pair.modNat.isLt)]
  simp only [certSig_coe]
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  ring

/-- The packed moment lookup is symmetric before any mathematical soundness assumptions. -/
theorem prePairValue_comm (left right : Fin 272) :
    preEpsWitnessInt.pairValue (signaturePairIndex left right) =
      preEpsWitnessInt.pairValue (signaturePairIndex right left) := by
  simp only [preEpsWitnessInt, certPairValue, signaturePairIndex_divNat,
    signaturePairIndex_modNat, triIdx_comm]

/-- The high packed moment lane is symmetric by its triangular storage. -/
theorem preMomentTop_comm (left right : Fin 272) :
    preEpsWitnessInt.momentTop left right = preEpsWitnessInt.momentTop right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentTop, prePairValue_comm]

/-- The low packed moment lane is symmetric by its triangular storage. -/
theorem preMomentPred_comm (left right : Fin 272) :
    preEpsWitnessInt.momentPred left right = preEpsWitnessInt.momentPred right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentPred, prePairValue_comm]

end PrimeGaps.Gap246
end

namespace PrimeGaps.Gap246
theorem verifiedPairs : ∀ p, preEpsWitnessInt.pairValue p = preEpsWitnessInt.directPairValue p :=
  prePairValue_eq_direct (fun t ht s hs =>
    (cert246Data.factorial_moment_pairs_50 s t (lt_of_le_of_lt hs ht) ht).1)
theorem certMomentPred_lt (pair : Fin (preEpsWitnessInt.S * preEpsWitnessInt.S)) :
    facMomentDirect 49
        (preEpsWitnessInt.sig pair.divNat) (preEpsWitnessInt.sig pair.modNat) <
      preEpsWitnessInt.momentRadix := by
  change Fin (272 * 272) at pair
  change facMomentDirect 49 (certSig pair.divNat) (certSig pair.modNat) < 2 ^ 256
  rw [facMomentDirect_eq 49 (certSig pair.divNat) (certSig pair.modNat)
    (certSig_zeroFree pair.divNat pair.divNat.isLt)
    (certSig_zeroFree pair.modNat pair.modNat.isLt)]
  simpa only [certSig_coe] using (cert246Data.factorial_moment_pairs_50 pair.divNat pair.modNat pair.divNat.isLt pair.modNat.isLt).2

end PrimeGaps.Gap246


private theorem forms_exact {K epsilonDenominator degreeBound : ℕ}
    (C : PreEpsCertificateExplicitDagInt K epsilonDenominator degreeBound)
    (pairs : ∀ p, C.pairValue p = C.directPairValue p)
    (bounds : ∀ p : Fin (C.S * C.S),
      facMomentDirect (K - 1) (C.sig p.divNat) (C.sig p.modNat) < C.momentRadix) :
    (∑ i, ∑ j, (C.lhsPairTerm i j : ℚ)) =
      (epsDenom K epsilonDenominator degreeBound : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        IEpsExplicit K (1 / epsilonDenominator) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) ∧
    (∑ i, ∑ j, (C.rhsPairTerm i j : ℚ)) =
      (epsDenom K epsilonDenominator degreeBound : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        JEpsExplicit K (1 / epsilonDenominator) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) := by
    have hI (i j : Fin C.N) :
        (C.iPair (C.a i) (C.sigIndex i)
          (C.a j) (C.sigIndex j) : ℚ) =
          epsDenom K epsilonDenominator degreeBound *
            IEpsExplicit K (1 / epsilonDenominator) (C.a i)
              (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
              (C.sig (C.sigIndex j) : Multiset ℕ) := by
      rw [C.iPair_eq pairs bounds]
      exact IEpsExplicitNat_cast K epsilonDenominator degreeBound _ _ _ _
        C.epsilon_pos (by
          have hi := C.degree i
          have hj := C.degree j
          have hpair := C.degree_pair_bound
          simpa using (show (C.a i + C.a j) +
              ((C.sig (C.sigIndex i)).sum +
                (C.sig (C.sigIndex j)).sum) ≤ K by omega))
    have hJ (i j : Fin C.N) :
        (C.jPair (C.a i) (C.sigIndex i)
          (C.a j) (C.sigIndex j) : ℚ) =
          epsDenom K epsilonDenominator degreeBound *
            JEpsExplicit K (1 / epsilonDenominator) (C.a i)
              (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
              (C.sig (C.sigIndex j) : Multiset ℕ) := by
      rw [C.jPair_eq pairs bounds]
      exact JEpsExplicitNat_cast K epsilonDenominator degreeBound _ _ _ _
        (by simpa using C.zeroFree (C.sigIndex i))
        (by simpa using C.zeroFree (C.sigIndex j))
        C.epsilon_pos C.degree_pos C.degree_pair_bound
        (by simpa using C.degree i) (by simpa using C.degree j)

    constructor
    · simp only [PreEpsCertificateExplicitDagInt.lhsPairTerm, Int.cast_mul, Int.cast_natCast,
        hI, Finset.mul_sum, mul_assoc, mul_comm]
    · simp only [PreEpsCertificateExplicitDagInt.rhsPairTerm, Int.cast_mul, Int.cast_natCast,
        hJ, Finset.mul_sum, mul_assoc, mul_comm]

theorem solution :
    let C := preEpsWitnessInt
    (∑ i, ∑ j, (C.lhsPairTerm i j : ℚ)) =
      (epsDenom 50 (25 : ℕ) 25 : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        IEpsExplicit 50 (1 / (25 : ℕ)) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) ∧
    (∑ i, ∑ j, (C.rhsPairTerm i j : ℚ)) =
      (epsDenom 50 (25 : ℕ) 25 : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        JEpsExplicit 50 (1 / (25 : ℕ)) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) := by
  exact forms_exact preEpsWitnessInt verifiedPairs certMomentPred_lt
