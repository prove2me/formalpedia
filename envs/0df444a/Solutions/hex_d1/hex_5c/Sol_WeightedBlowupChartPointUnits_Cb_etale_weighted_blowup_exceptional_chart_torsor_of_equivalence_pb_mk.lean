-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.pb_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:09:47.126785+00:00
-- url     : https://prove2.me/submissions/da188a05-443e-408c-ae38-dce85c729742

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
theorem _root_.solution {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ}
    (a : (A.obj n).obj T) (b : (B.obj n).obj T) (h : (f.app n).app T a = (g.app n).app T b) :
    ∃ x : ((pullback f g).obj n).obj T, ((pullback.fst f g).app n).app T x = a ∧
      ((pullback.snd f g).app n).app T x = b := by
  have hp := (IsPullback.of_hasPullback f g).map (evF n T)
  refine ⟨hp.lift (TypeCat.ofHom fun _ : PUnit => a) (TypeCat.ofHom fun _ => b) (by ext _; exact h) PUnit.unit, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (hp.lift_fst _ _ _) PUnit.unit
  · exact ConcreteCategory.congr_hom (hp.lift_snd _ _ _) PUnit.unit
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
