-- Prove2me | solution 2 for GlobalTheory.T.frobenius_formalLog_sub_smul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:39.906906+00:00
-- url     : https://prove2.me/submissions/4b10ad7e-aea6-477f-a6bb-27d39acfaf6a

import Mathlib
import Definitions.hex_28.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFormalLogSubSmulIntegral
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFormalLogSubSmulIntegralStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_04.hex_be.Thm_GlobalTheory_QLog_in_frob_formalLog_sub_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] [Algebra ℚ Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σB : B →+* B) (s : Q →+* Q), (∀ b, s (algebraMap B Q b) = algebraMap B Q (σB b)) → (∀ b, (p : B) ∣ σB b - b ^ p) → ∀ (d : ℕ) (g : MvPowerSeries (Fin d) B), constantCoeff g = 1 → In (⊤ : Ideal B) (frob p s (formalLog (map (algebraMap B Q) g)) - (p : Q) • formalLog (map (algebraMap B Q) g)) := by
  first | exact @GlobalTheory.QLog.in_frob_formalLog_sub_smul | exact GlobalTheory.QLog.in_frob_formalLog_sub_smul | (intros; apply GlobalTheory.QLog.in_frob_formalLog_sub_smul <;> assumption)
end _root_.GlobalTheory.T
