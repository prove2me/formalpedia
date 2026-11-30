-- Prove2me | Theorems.hex_3d.hex_8b.Thm_GlobalTheory_DbarSmooth_contDiffOn_contr
-- name    : GlobalTheory.DbarSmooth.contDiffOn_contr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:26.964286+00:00
-- url     : https://prove2.me/theorems/3d8b1f0a-543b-4d5f-bdde-9345d38995b9
-- title:
--   Dbar Smooth: cont Diff On contr
-- statement:
--   The Dbar Smooth construction uses the cont Diff On contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L48-L57

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.DbarSmooth.contDiffOn_contr {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} (i : Fin m)
    {U : Set X} {F : X → Ext m} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun x => contr i (F x)) U := by sorry
