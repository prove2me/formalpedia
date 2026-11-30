-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.eval_toWtS_gapS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:10:13.729398+00:00
-- url     : https://prove2.me/submissions/8e7e6321-f392-413f-b93b-50d6589299d7

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {Ψ : Type} {N : ℕ} (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ) (lam : Ψ × Fin N → ℝ)
    (s : ℝ) : eval (fun o => o.elim s lam) (toWtS Q) = eval (gapS lam s) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [toWtS]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases i with
    | none => simp [toWtS, gapS]
    | some q =>
      simp only [toWtS, gapS, gap, aeval_X, eval_X, Option.elim_some, eval_rename]
      rfl
end GlobalTheory.CompanionTheory.Ar.PB
