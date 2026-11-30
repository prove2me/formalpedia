-- Prove2me | Theorems.hex_0f.hex_7a.Thm_GlobalTheory_DbarSmooth_contDiffOn_d01
-- name    : GlobalTheory.DbarSmooth.contDiffOn_d01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:31.362286+00:00
-- url     : https://prove2.me/theorems/0f7a6914-ae59-5ae7-b782-330a78ddab00
-- title:
--   Dbar Smooth: cont Diff On d01
-- statement:
--   The Dbar Smooth construction uses the cont Diff On d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L16-L21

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

theorem GlobalTheory.DbarSmooth.contDiffOn_d01 {m : ℕ} {U : Set (Pt E g)} (hU : IsOpen U) {s : Pt E g → Ext m}
    (hs : ContDiffOn ℝ ∞ s U) (v : Pt E g) : ContDiffOn ℝ ∞ (fun Q => d01 s Q v) U := by sorry
