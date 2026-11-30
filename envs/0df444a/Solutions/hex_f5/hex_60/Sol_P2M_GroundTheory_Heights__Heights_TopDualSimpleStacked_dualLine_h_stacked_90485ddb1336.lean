-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_dualLine_h_stacked_90485ddb1336
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:40.60078+00:00
-- url     : https://prove2.me/submissions/762c93c2-61c4-4316-9cbb-f6ac2dc938cd

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_da.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_dualEmbMatrix_mulVec_196f3ef5bb03
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.TopDualSimpleStacked
theorem _root_.solution {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b)))
    {b' : Module.Basis T ℤ (dualLattice F')} (hb' : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b')))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (w : (Σ _ : Unit, T) → ℂ) :
    (dualLine F.withStdMetric b hb).h (fun p => (a p.2 : ℂ) * w p) = (dualLine F'.withStdMetric b' hb').h w := by
  have hrecF : dualRecover b hb (fun t => (a t : ℂ) * w ⟨(), t⟩) = dualRecover b' hb' (fun t => w ⟨(), t⟩) := by
    unfold dualRecover
    rw [LinearEquiv.symm_apply_eq]
    funext t
    rw [LinearEquiv.ofBijective_apply, Matrix.mulVecLin_apply, dualEmbMatrix_mulVec hab]
    congr 1
    have := (LinearEquiv.ofBijective (Matrix.mulVecLin (dualEmbMatrix b')) hb').apply_symm_apply
      (fun t => w ⟨(), t⟩)
    rw [LinearEquiv.ofBijective_apply, Matrix.mulVecLin_apply] at this
    exact (congrFun this t).symm
  have hrec : dualRecover (F := F.withStdMetric) b hb (fun t => (a t : ℂ) * w ⟨(), t⟩) =
      dualRecover (F := F'.withStdMetric) b' hb' (fun t => w ⟨(), t⟩) := hrecF
  show Real.sqrt (dualNormSq (F := F.withStdMetric) b hb fun t => (a t : ℂ) * w ⟨(), t⟩) =
    Real.sqrt (dualNormSq (F := F'.withStdMetric) b' hb' fun t => w ⟨(), t⟩)
  simp only [dualNormSq, hrec]
  rfl
end GroundTheory.Heights₂.Heights.TopDualSimpleStacked
