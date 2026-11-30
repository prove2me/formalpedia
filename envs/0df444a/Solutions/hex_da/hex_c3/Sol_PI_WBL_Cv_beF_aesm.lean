-- Prove2me | solution 1 for PI.WBL.Cv.beF_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:41.263118+00:00
-- url     : https://prove2.me/submissions/2aa74f8d-3e36-49c4-a3f2-ac328ca81f60

import Definitions.hex_c9.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PartAIff
import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
import Theorems.hex_c5.hex_3c.Thm_PI_WBL_Cv_psi_cont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (w v : H)
    (hπm : AEStronglyMeasurable (fun x : Mt k r => π (Matrix.of x)⁻¹) μW)
    (hco : AEStronglyMeasurable (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ)
      (μW.prod μN)) :
    AEStronglyMeasurable (beF z c π σ w v) (μW.prod μN) := by
  have hps : Continuous fun p : Mt k r × Mt k r => star (psi k r z c (Matrix.of p.2)) :=
    (continuous_star.comp (psi_cont z c)).comp continuous_snd
  have hπ2 : AEStronglyMeasurable (fun p : Mt k r × Mt k r => π (Matrix.of p.1)⁻¹) (μW.prod μN) := by
    first
      | exact hπm.comp_fst
      | exact hπm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      | exact hπm.prod_fst
  exact (hco.mul hps.aestronglyMeasurable).smul hπ2
end PI.WBL.Cv
