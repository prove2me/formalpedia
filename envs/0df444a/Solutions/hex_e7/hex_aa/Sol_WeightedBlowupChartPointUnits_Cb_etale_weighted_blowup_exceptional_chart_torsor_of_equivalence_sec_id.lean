-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.sec_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:15:40.010352+00:00
-- url     : https://prove2.me/submissions/54427318-bd14-4f8a-9011-001c3d2caee8

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
import Theorems.hex_5d.hex_ca.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX_comp
import Theorems.hex_f4.hex_52.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_wa_rW
import Theorems.hex_02.hex_6a.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_abs_cancel
import Theorems.hex_c0.hex_b8.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_opn_mono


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
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I)
    (g : sch.obj (Uo d R I) ⟶ Xs d R)
    (hg : g ≫ pullback.fst (wb d R) (pr d R).hom = sch.map (off (MvPolynomial (Fin d) R) I).ι ≫ wa d R) :
    g ≫ rX I hI = 𝟙 _ :=
  abs_cancel g (rX I hI) (sch.map (off (MvPolynomial (Fin d) R) I).ι) (pullback.fst (wb d R) (pr d R).hom) (wa d R)
    (rW d R) (opn_mono (off (MvPolynomial (Fin d) R) I)) (rX_comp I hI) hg wa_rW
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
