-- Prove2me | Theorems.hex_10.hex_85.Thm_GlobalTheory_DbarExt_dbarAnti_extForm_eq_zero
-- name    : GlobalTheory.DbarExt.dbarAnti_extForm_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:53.159959+00:00
-- url     : https://prove2.me/theorems/108555d0-c636-5456-a7f7-937f3479f405
-- title:
--   Dbar Ext: dbar Anti ext Form eq zero
-- statement:
--   The Dbar Ext construction uses the dbar Anti ext Form eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarExtensionFormZero.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarExtensionFormZero.lean#L38-L54

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_fc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZero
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
open GlobalTheory GlobalTheory.DbarExt
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

theorem GlobalTheory.DbarExt.dbarAnti_extForm_eq_zero {m l : Type} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H)
    (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (η₁ η₂ : V) :
    dbarAnti (extForm H) z η₁ η₂ = 0 := by sorry
