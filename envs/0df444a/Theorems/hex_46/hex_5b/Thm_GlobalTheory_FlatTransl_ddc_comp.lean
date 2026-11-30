-- Prove2me | Theorems.hex_46.hex_5b.Thm_GlobalTheory_FlatTransl_ddc_comp
-- name    : GlobalTheory.FlatTransl.ddc_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:01:51.444781+00:00
-- url     : https://prove2.me/theorems/465b312b-3bf2-494a-8bc0-84fc3f5464ee
-- title:
--   Flat Transl: ddc comp
-- statement:
--   The Flat Transl construction uses the ddc comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L37-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L37-L86

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTransl
open Filter Topology
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.FlatTransl.ddc_comp {U : Set (Pt E g)} (hU : IsOpen U) {T : Pt E g → Pt E g}
    (hTd : DifferentiableOn ℂ T U) (hTs : ContDiffOn ℝ 2 T U) (hTU : Set.MapsTo T U U)
    {u : Pt E g → ℝ} (hu : ContDiffOn ℝ 2 u U) {P : Pt E g} (hP : P ∈ U) (v w : Pt E g) :
    ddc (u ∘ T) P v w = ddc u (T P) (fderiv ℝ T P v) (fderiv ℝ T P w) := by sorry
