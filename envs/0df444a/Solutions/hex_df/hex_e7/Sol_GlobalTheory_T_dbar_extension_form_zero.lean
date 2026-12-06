-- Prove2me | solution 1 for GlobalTheory.T.dbar_extension_form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:38.355438+00:00
-- url     : https://prove2.me/submissions/af4718f6-da95-4324-a062-74890c6e9054

import Mathlib
import Definitions.hex_fc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZero
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZeroStatement
import Theorems.hex_10.hex_85.Thm_GlobalTheory_DbarExt_dbarAnti_extForm_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (η₁ η₂ : V), dbarAnti (extForm H) z η₁ η₂ = 0 := by
  first | exact @GlobalTheory.DbarExt.dbarAnti_extForm_eq_zero | exact GlobalTheory.DbarExt.dbarAnti_extForm_eq_zero | (intros; apply GlobalTheory.DbarExt.dbarAnti_extForm_eq_zero <;> assumption)
end _root_.GlobalTheory.T
