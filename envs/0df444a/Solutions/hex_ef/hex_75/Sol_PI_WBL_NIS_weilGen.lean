-- Prove2me | solution 1 for PI.WBL.NIS.weilGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:01:21.160141+00:00
-- url     : https://prove2.me/submissions/e568bb3c-a941-4394-9d0d-8e4e14781e02

import Definitions.hex_e2.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdPair
import Definitions.hex_d3.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdGen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_06.Thm_PI_WBL_FSW_measurable_psiMap
import Theorems.hex_2e.hex_e0.Thm_PI_WBL_FSW_quot_map
import Theorems.hex_0a.hex_98.Thm_PI_WBL_FSW_sfinite_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
variable {k r : ℕ}
namespace PI.WBL.NIS
theorem _root_.solution {μG μW μN ν : Measure (Mt k r)} [SFinite μW] [SFinite μN]
    (hHaar : IsHaarOn (UH (Hpk k r)) μG) (hq : IsQuotMeas μG (muSof μW μN) ν)
    (F : Mx k r → ℂ) (hF : Integrable (fun x : Mt k r => F (Matrix.of x)) μG) :
    (∀ᵐ x ∂ν, Integrable (fun p => F (sM p * Matrix.of x)) (μW.prod μN)) ∧
    Integrable (fun x : Mt k r => ∫ p, F (sM p * Matrix.of x) ∂(μW.prod μN)) ν ∧
    ∫ x, F (Matrix.of x) ∂μG = ∫ x, (∫ p, F (sM p * Matrix.of x) ∂(μW.prod μN)) ∂ν := by
  haveI : SigmaFinite μG := hHaar.1
  haveI : SFinite (muSof μW μN) := by unfold muSof; infer_instance
  haveI : SFinite ν := sfinite_quot hHaar.2.1 hq
  have hmap := quot_map hq
  rw [hmap] at hF
  have hF' : Integrable ((fun x : Mt k r => F (Matrix.of x)) ∘ psiMap) (ν.prod (μW.prod μN)) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_psiMap.aemeasurable).1 hF
  refine ⟨hF'.prod_right_ae, hF'.integral_prod_left, ?_⟩
  rw [hmap, integral_map measurable_psiMap.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ hF'
end PI.WBL.NIS
