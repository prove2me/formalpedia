-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitVacuumEigenvectors.commF_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:36.666003+00:00
-- url     : https://prove2.me/submissions/9da366da-9f1a-4711-adc5-6c318f886a03

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_05.hex_6e.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilOrthogonalFiniteCover
import Definitions.hex_ca.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Theorems.hex_d3.hex_c6.Thm_PositivityTheory_ThKW_SplitVacuumEigenvectors_commF_add_right
import Theorems.hex_15.hex_38.Thm_PositivityTheory_ThKW_SplitVacuumEigenvectors_commF_zero_right
import Theorems.hex_37.hex_91.Thm_GlobalTheory_SplitVacF_commF_add_right
import Theorems.hex_af.hex_f7.Thm_GlobalTheory_SplitVacF_commF_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitVacuumEigenvectors
open GlobalTheory.SplitInvFormF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
  {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKW.SplitVacuumEigenvectors
theorem _root_.solution (u y : WOF F E nS nT) : commF σ JS JT xi0 ψ u (-y) * commF σ JS JT xi0 ψ u y = 1 := by
  rw [← commF_add_right, neg_add_cancel, commF_zero_right]
end PositivityTheory.ThKW.SplitVacuumEigenvectors
