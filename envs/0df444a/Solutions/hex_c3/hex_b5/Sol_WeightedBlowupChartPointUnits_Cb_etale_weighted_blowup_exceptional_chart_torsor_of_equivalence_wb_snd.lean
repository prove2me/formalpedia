-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.wb_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:10:37.90464+00:00
-- url     : https://prove2.me/submissions/bb5455bf-af69-449f-871a-d570b0f79544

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
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
theorem _root_.solution {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : ((W d R).obj n).obj T) :
    ((prod.snd : PR (d + 1) 0 R ⟶ _).app n).app T (((wb d R).app n).app T a) = bas a := by
  have e1 : wb d R ≫ prod.snd = prod.snd ≫ 𝟙 _ := prod.map_snd _ _
  rw [Category.comp_id] at e1
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e1 n) T) a
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
