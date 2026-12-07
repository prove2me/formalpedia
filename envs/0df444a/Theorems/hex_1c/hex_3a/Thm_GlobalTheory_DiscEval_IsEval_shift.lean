-- Prove2me | Theorems.hex_1c.hex_3a.Thm_GlobalTheory_DiscEval_IsEval_shift
-- name    : GlobalTheory.DiscEval.IsEval.shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:10.720032+00:00
-- url     : https://prove2.me/theorems/1c3a75fa-1bdc-59c5-adf9-58d30a8a9338
-- title:
--   Is Eval: shift
-- statement:
--   The Is Eval construction uses the shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L39-L47

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable {p : ℕ} {A K C B : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B]
  {i : C →+* B} {κ : K →+* B} {a : A →+* K}

theorem GlobalTheory.DiscEval.IsEval.shift [IsHausdorff (Ideal.span {(p : C)}) C] (hi : Function.Injective i) (hp : IsUnit (p : B))
    {L : PowerSeries K} {x : C} {y u : B} (h : IsEval p i κ L (i x) y)
    (hu : IsEval p i κ (PowerSeries.mk fun k => coeff (k + 1) L) (i x) u) :
    y = κ (coeff 0 L) + i x * u := by sorry
