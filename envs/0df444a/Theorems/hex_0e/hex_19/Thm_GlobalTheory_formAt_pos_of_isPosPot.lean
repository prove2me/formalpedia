-- Prove2me | Theorems.hex_0e.hex_19.Thm_GlobalTheory_formAt_pos_of_isPosPot
-- name    : GlobalTheory.formAt_pos_of_isPosPot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:12.950942+00:00
-- url     : https://prove2.me/theorems/0e1907fe-f357-4647-b978-80d5b2542bdc
-- title:
--   Global Theory: form At pos of is Pos Pot
-- statement:
--   The Global Theory construction uses the form At pos of is Pos Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialFormPos.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialFormPos.lean#L10-L58

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open Filter Topology
open GlobalTheory

theorem GlobalTheory.formAt_pos_of_isPosPot {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hP : IsPotential A P)
    (hpos : IsPosPot A P) (hψ : IsCompatChart A ψ) (z : Fin e → ℂ) (hz : z ∈ ψ.target)
    (w : Fin e → ℂ) (hw : w ≠ 0) : 0 < formAt ψ P z w := by sorry
