-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.wa_rW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:46.719518+00:00
-- url     : https://prove2.me/submissions/cf2b85c0-fb43-457d-9a2f-8554e26f054a

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
import Theorems.hex_9f.hex_b2.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ptOf_ringOf
import Theorems.hex_3e.hex_26.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ringOf_specMap
import Theorems.hex_ac.hex_72.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ratio_wvec1
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
theorem _root_.solution : wa d R ≫ rW d R = 𝟙 _ := by
  ext n T f
  have h1 : chn ((((wa d R).app n).app T) f) = (((Wpt (wvec1 MvPolynomial.X)).app n).app T f) := by
    change ((wa d R ≫ prod.fst).app n).app T f = _
    rw [wa, prod.lift_fst]
  have h2 : bas ((((wa d R).app n).app T) f) = ((spMap (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)).app n).app T f := by
    change ((wa d R ≫ prod.snd).app n).app T f = _
    rw [wa, prod.lift_snd]
  change ptW (((wa d R).app n).app T f) = f
  rw [ptW, h1, h2]
  change ptOf (ringA (f ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)))
    ((WVec.map d f).obj (wvec1 MvPolynomial.X))) = f
  have key : ∀ f' : T.unop ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) R)),
      ringA (f' ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)))
        ((WVec.map d f').obj (wvec1 MvPolynomial.X)) = ringOf f' := by
    intro f'
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ringA, ringOf_specMap]
    · intro k
      simp only [ringA, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ratio_map, ratio_wvec1]
      rfl
  rw [key f]
  exact ptOf_ringOf f
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
