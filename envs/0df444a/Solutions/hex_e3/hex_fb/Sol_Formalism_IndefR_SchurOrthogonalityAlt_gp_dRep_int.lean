-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:58:08.002681+00:00
-- url     : https://prove2.me/submissions/09f7a806-2bf1-4807-9595-a8280014be5f

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_9b.hex_7b.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_norm
import Theorems.hex_5a.hex_b3.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_one
import Theorems.hex_fc.hex_ed.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sv_hasDerivAt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) {G : PI.UpqRep.UJ (M.ε τ) → M.H τ} (hG : Continuous G)
    (hG' : Continuous fun h => dRep (M.rep τ) X (G h))
    (hsv : ∀ h, SmoothVec (lieAt V τ) (M.rep τ) (G h)) :
    dRep (M.rep τ) X (∫ h, Φ (PI.UpqRep.umat h) • G h ∂(PI.UpqRep.muG (M.ε τ))) =
      ∫ h, Φ (PI.UpqRep.umat h) • dRep (M.rep τ) X (G h) ∂(PI.UpqRep.muG (M.ε τ)) := by
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hum : Continuous (PI.UpqRep.umat : PI.UpqRep.UJ (M.ε τ) → Matrix (Fin V.rank) (Fin V.rank) ℂ) :=
    (PI.KFinSmoothW.Gard.umat_closedEmb (M.ε τ)).continuous
  have hΦu : Continuous (fun h : PI.UpqRep.UJ (M.ε τ) => Φ (PI.UpqRep.umat h)) := hΦ.comp hum
  have hΦuc : HasCompactSupport (fun h : PI.UpqRep.UJ (M.ε τ) => Φ (PI.UpqRep.umat h)) :=
    hΦc.comp_isClosedEmbedding (PI.KFinSmoothW.Gard.umat_closedEmb (M.ε τ))
  have hint : Integrable (fun h => Φ (PI.UpqRep.umat h) • G h) (PI.UpqRep.muG (M.ε τ)) :=
    (hΦu.smul hG).integrable_of_hasCompactSupport (hΦuc.smul_right (f' := G))
  have e1 : (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X))
        (∫ h, Φ (PI.UpqRep.umat h) • G h ∂(PI.UpqRep.muG (M.ε τ)))) =
      fun t => ∫ h, Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (G h) ∂(PI.UpqRep.muG (M.ε τ)) := by
    funext t
    rw [← (M.rep τ (NormedSpace.exp (t • X))).integral_comp_comm hint]
    congr 1
    funext h
    exact map_smul _ _ _
  have hbi : Integrable (fun h => ‖Φ (PI.UpqRep.umat h)‖ * ‖dRep (M.rep τ) X (G h)‖) (PI.UpqRep.muG (M.ε τ)) :=
    (hΦu.norm.mul hG'.norm).integrable_of_hasCompactSupport (hΦuc.norm.mul_right)
  have hFm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun h => Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (G h)) (PI.UpqRep.muG (M.ε τ)) :=
    Eventually.of_forall fun t =>
      (hΦu.smul ((M.rep τ (NormedSpace.exp (t • X))).continuous.comp hG)).aestronglyMeasurable
  have hFi : Integrable (fun h => Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp ((0 : ℝ) • X)) (G h))
      (PI.UpqRep.muG (M.ε τ)) :=
    (hΦu.smul ((M.rep τ (NormedSpace.exp ((0 : ℝ) • X))).continuous.comp hG)).integrable_of_hasCompactSupport
      (hΦuc.smul_right (f' := fun h => M.rep τ (NormedSpace.exp ((0 : ℝ) • X)) (G h)))
  have hF'm : AEStronglyMeasurable (fun h => Φ (PI.UpqRep.umat h) •
      M.rep τ (NormedSpace.exp ((0 : ℝ) • X)) (dRep (M.rep τ) X (G h))) (PI.UpqRep.muG (M.ε τ)) :=
    (hΦu.smul ((M.rep τ (NormedSpace.exp ((0 : ℝ) • X))).continuous.comp hG')).aestronglyMeasurable
  have hbd : ∀ᵐ h ∂(PI.UpqRep.muG (M.ε τ)), ∀ t ∈ ball (0 : ℝ) 1,
      ‖Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (dRep (M.rep τ) X (G h))‖ ≤
        ‖Φ (PI.UpqRep.umat h)‖ * ‖dRep (M.rep τ) X (G h)‖ := by
    refine Eventually.of_forall fun h t _ => le_of_eq ?_
    rw [norm_smul, gp_rep_norm M τ (gp_exp_mem τ hX t)]
  have hdiff : ∀ᵐ h ∂(PI.UpqRep.muG (M.ε τ)), ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (u • X)) (G h))
        (Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (dRep (M.rep τ) X (G h))) t :=
    Eventually.of_forall fun h t _ => (gp_sv_hasDerivAt (hsv h) hX t).const_smul (Φ (PI.UpqRep.umat h))
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := PI.UpqRep.muG (M.ε τ))
    (F := fun (t : ℝ) h => Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (G h))
    (F' := fun (t : ℝ) h => Φ (PI.UpqRep.umat h) • M.rep τ (NormedSpace.exp (t • X)) (dRep (M.rep τ) X (G h)))
    (x₀ := 0) (bound := fun h => ‖Φ (PI.UpqRep.umat h)‖ * ‖dRep (M.rep τ) X (G h)‖)
    (ball_mem_nhds (0 : ℝ) one_pos) hFm hFi hF'm hbd hbi hdiff).2
  have e0 : M.rep τ (NormedSpace.exp ((0 : ℝ) • X)) = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, gp_rep_one]
  show deriv (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X))
      (∫ h, Φ (PI.UpqRep.umat h) • G h ∂(PI.UpqRep.muG (M.ε τ)))) 0 = _
  rw [e1, hD.deriv, e0]
  rfl
end Formalism.IndefR.SchurOrthogonalityAlt
