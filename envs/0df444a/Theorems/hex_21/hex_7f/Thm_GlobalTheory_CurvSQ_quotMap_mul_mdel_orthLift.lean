-- Prove2me | Theorems.hex_21.hex_7f.Thm_GlobalTheory_CurvSQ_quotMap_mul_mdel_orthLift
-- name    : GlobalTheory.CurvSQ.quotMap_mul_mdel_orthLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:08.173063+00:00
-- url     : https://prove2.me/theorems/217f8442-6722-5458-adab-dd57b6eb3943
-- title:
--   Curv SQ: quot Map mul mdel orth Lift
-- statement:
--   The Curv SQ construction uses the quot Map mul mdel orth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingTorsionPoints.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingTorsionPoints.lean#L42-L44

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CurvSubQuotTautPairGram
import Definitions.hex_a8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPoints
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
noncomputable section
open GlobalTheory GlobalTheory.CurvSQ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.CurvSQ.quotMap_mul_mdel_orthLift (H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ) (z ξ : V) :
    quotMap m l * mdel (fun x => orthLift (H x)) z ξ = 0 := by sorry
