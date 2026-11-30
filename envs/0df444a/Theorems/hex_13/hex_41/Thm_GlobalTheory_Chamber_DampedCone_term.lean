-- Prove2me | Theorems.hex_13.hex_41.Thm_GlobalTheory_Chamber_DampedCone_term
-- name    : GlobalTheory.Chamber.DampedCone.term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:27.891557+00:00
-- url     : https://prove2.me/theorems/13411b10-9537-4b80-877e-0dbf7f87588f
-- title:
--   Damped Cone: term
-- statement:
--   The Damped Cone construction uses the term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L316-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L316-L344

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.term (h : IsPar P) (hSP : S ⊆ P) (hRS : R ⊆ S) (Y l m : A0 k) (hm : ∀ i, 0 < ⟪m, gen P S R i⟫_ℝ) :
    Integrable (fun H : aMQ (aP P) R => eLC l m H *
      (((-1) ^ (S \ R).card * tau P S H * tauHat S R (H - Y) : ℝ) : ℂ)) ∧
    ∫ H : aMQ (aP P) R, eLC l m H * (((-1) ^ (S \ R).card * tau P S H * tauHat S R (H - Y) : ℝ) : ℂ) =
      (-1) ^ (P \ S).card * epsOfC (P \ S) (wt S) l m * epsOfC (S \ R) (rt S) l m * eLC l m (pr S Y - pr R Y) := by sorry
