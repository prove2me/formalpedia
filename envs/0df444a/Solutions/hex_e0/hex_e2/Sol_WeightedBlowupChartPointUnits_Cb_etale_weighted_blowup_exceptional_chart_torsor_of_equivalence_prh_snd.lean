-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.prh_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:07.197167+00:00
-- url     : https://prove2.me/submissions/7f7046d8-f943-4af9-b6f9-17ebe847d123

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
theorem _root_.solution {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (b : ((PR (d + 1) 1 R).obj n).obj T) :
    ((prod.snd : PR (d + 1) 0 R ⟶ _).app n).app T (((pr d R).hom.app n).app T b) =
      ((prod.snd : PR (d + 1) 1 R ⟶ sp R).app n).app T b := by
  have e2 : (pr d R).hom ≫ (prod.snd : PR (d + 1) 0 R ⟶ _) = prod.snd ≫ 𝟙 _ := prod.map_snd _ _
  rw [Category.comp_id] at e2
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e2 n) T) b
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
