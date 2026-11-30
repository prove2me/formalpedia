-- Prove2me | Theorems.hex_3e.hex_26.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ringOf_specMap
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.ringOf_specMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:08:44.957709+00:00
-- url     : https://prove2.me/theorems/3e26516e-5ed1-4dc6-abff-05c1d6c9eab3
-- title:
--   etale weighted blowup exceptional chart torsor of equivalence: ring Of spec Map
-- statement:
--   The etale weighted blowup exceptional chart torsor of equivalence construction uses the ring Of spec Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L306-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L306-L311

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.ringOf_specMap {A B : Type} [CommRing A] [CommRing B] {U : Scheme.{0}} (h : U ⟶ Spec (CommRingCat.of B))
    (φ : A →+* B) : ringOf (h ≫ Spec.map (CommRingCat.ofHom φ)) = (ringOf h).comp φ := by sorry
