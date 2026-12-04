-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_foldr_replicate_eq_1078afacbf90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:53.019434+00:00
-- url     : https://prove2.me/submissions/85102d72-a334-466b-b070-786361ee6f79

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm
variable {ε : Fin n → Bool} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
theorem _root_.solution {α : Type*} (f : α → H → H) (X : α) (m : ℕ) (x : H) :
    (List.replicate m X).foldr f x = (f X)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
