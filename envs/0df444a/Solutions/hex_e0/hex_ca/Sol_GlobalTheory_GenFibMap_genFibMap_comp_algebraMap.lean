-- Prove2me | solution 1 for GlobalTheory.GenFibMap.genFibMap_comp_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:45:32.369512+00:00
-- url     : https://prove2.me/submissions/0502d07d-f28a-4fda-9826-08e0e82ce96e

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_74.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapCompAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GenFibMap
variable {A A' A'' X X' X'' : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing X]
  [CommRing X'] [CommRing X''] [Algebra A X] [Algebra A' X'] [Algebra A'' X'']
namespace GlobalTheory.GenFibMap
theorem _root_.solution (φ : A →+* A') (χ : X →+* X')
    (hc : ∀ a, χ (algebraMap A X a) = algebraMap A' X' (φ a))
    (hφ : ∀ a ∈ nonZeroDivisors A, φ a ∈ nonZeroDivisors A')
    (P : Ideal X) [P.IsPrime] (P' : Ideal X') [P'.IsPrime] (hP : P = P'.comap χ) :
    (genFibMap φ χ hc hφ P P' hP).comp
        (algebraMap (Localization.AtPrime P) (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime P))) =
      (algebraMap (Localization.AtPrime P') (GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime P'))).comp
        (Localization.localRingHom P P' χ hP) :=
  IsLocalization.map_comp _
end GlobalTheory.GenFibMap
