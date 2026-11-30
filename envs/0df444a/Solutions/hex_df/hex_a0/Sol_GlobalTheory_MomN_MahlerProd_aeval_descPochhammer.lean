-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.aeval_descPochhammer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:30.068857+00:00
-- url     : https://prove2.me/submissions/f7c58baf-5629-4388-9045-73c1d9ea1680

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open MvPolynomial
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℂ R] (z : R) (k : ℕ) :
    Polynomial.aeval z (descPochhammer ℂ k) = (descPochhammer ℤ k).smeval z := by
  rw [← descPochhammer_map (algebraMap ℤ ℂ), Polynomial.aeval_map_algebraMap, Polynomial.aeval_eq_smeval]
end GlobalTheory.MomN.MahlerProd
