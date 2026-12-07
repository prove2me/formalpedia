-- Prove2me | solution 1 for GlobalTheory.Unf.FB.UniRad.blkU_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:45:25.771138+00:00
-- url     : https://prove2.me/submissions/76a9e98f-ad31-4562-8bd0-ef9eb1e8b6d5

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
import Theorems.hex_9b.hex_5b.Thm_GlobalTheory_Unf_FB_UniRad_blkU_val
import Theorems.hex_55.hex_70.Thm_GlobalTheory_Unf_FB_UniRad_blk_rat
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
namespace GlobalTheory.Unf.FB.UniRad
theorem _root_.solution {U : Mx D (σ + 1) (σ + 1)} (hU : ∀ i j : Fin (σ + 1), (j < i → U i j = 0) ∧ U i i = 1)
    {γ : Matrix (Fin (σ + 1)) (Fin (σ + 1)) D.host.E} (hγ : rat γ = U) :
    (blkU hU).1 ∈ ratMx D σ σ ∧ ((blkU hU)⁻¹).1 ∈ ratMx D σ σ := by
  have ha1 : (blkU hU).1 = rat (blkQ γ) := by rw [blkU_val, ← hγ, blk_rat]
  have hdet : (blkQ γ).det = 1 := by
    apply incA_injective
    rw [map_one, RingHom.map_det]
    have e : (incA D).mapMatrix (blkQ γ) = blk U := by rw [← hγ, blk_rat]; rfl
    rw [e, det_blk hU]
  have e : rat (blkQ γ)⁻¹ ⬝ (blkU hU).1 = 1 := by
    rw [ha1, ← rat_mul, Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one), rat_one]
  refine ⟨by rw [ha1]; exact rat_mem _, ?_⟩
  have hinv : ((blkU hU)⁻¹).1 = rat (blkQ γ)⁻¹ := by
    calc ((blkU hU)⁻¹).1 = (rat (blkQ γ)⁻¹ ⬝ (blkU hU).1) ⬝ ((blkU hU)⁻¹).1 := by rw [e, Matrix.one_mul]
      _ = rat (blkQ γ)⁻¹ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hinv]; exact rat_mem _
end GlobalTheory.Unf.FB.UniRad
