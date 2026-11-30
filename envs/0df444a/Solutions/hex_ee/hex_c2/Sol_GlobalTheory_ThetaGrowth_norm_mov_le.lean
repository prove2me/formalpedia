-- Prove2me | solution 1 for GlobalTheory.ThetaGrowth.norm_mov_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:14:59.541365+00:00
-- url     : https://prove2.me/submissions/a9b87ae3-e611-4570-8d3c-437abc0c84e2

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_14.hex_10.Thm_GlobalTheory_OrientedHeis_compAt_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_WeilVacMove_compAt_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology Pointwise ENNReal
open GlobalTheory GlobalTheory.ThetaGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.ThetaGrowth
theorem _root_.solution (g : GA D S) (x y : GA D T) (u : RW T S) :
    ‖mov θ g (x * y)⁻¹ u‖ ≤ ‖mov θ g x⁻¹ u‖ * normInf θ T y := by
  have h0 : 0 ≤ normInf θ T y := by unfold normInf; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun τ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have e : mov θ g (x * y)⁻¹ u τ i j = ∑ k, compAt θ τ (Formalism.L2.Theta.mt T y⁻¹) i k * mov θ g x⁻¹ u τ k j := by
    unfold mov
    rw [mul_inv_rev, GlobalTheory.WeilVacMove.mt_mul, GlobalTheory.WeilVacMove.compAt_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_apply, Matrix.mul_assoc]
  have h1 : ∑ k, ‖compAt θ τ (Formalism.L2.Theta.mt T y⁻¹) i k‖ ≤ normInf θ T y :=
    (Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (norm_nonneg (infMat D.sp.cm.sig T.gram (θ τ) y i k))).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, (‖infMat D.sp.cm.sig T.gram (θ τ) y i j‖ +
        ‖infMat D.sp.cm.sig T.gram (θ τ) y⁻¹ i j‖)) (fun _ _ => by positivity) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun τ => ∑ i, ∑ j, (‖infMat D.sp.cm.sig T.gram (θ τ) y i j‖ +
        ‖infMat D.sp.cm.sig T.gram (θ τ) y⁻¹ i j‖)) (fun _ _ => by positivity) (Finset.mem_univ τ)))
  rw [e]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ k).trans (norm_le_pi_norm _ τ)))
    (norm_nonneg _)
end GlobalTheory.ThetaGrowth
