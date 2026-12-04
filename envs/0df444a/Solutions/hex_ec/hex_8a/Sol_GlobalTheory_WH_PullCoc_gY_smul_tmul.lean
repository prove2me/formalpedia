-- Prove2me | solution 1 for GlobalTheory.WH.PullCoc.gY_smul_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:00.078237+00:00
-- url     : https://prove2.me/submissions/a7aaf05d-be6b-4c2d-849c-7bb5005962ab

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
import Theorems.hex_8e.hex_90.Thm_P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b
import Theorems.hex_80.hex_d1.Thm_GlobalTheory_WH_PullCoc_pullback_kahler_smul
import Theorems.hex_03.hex_3b.Thm_GlobalTheory_WH_PullCoc_gY_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K']
  {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.WH.PullCoc
theorem _root_.solution (j2 : K →ₐ[ℂ] K') (a b : K) (w w' : DR ℂ K) :
    gY j2 ((a • w) ⊗ₜ (b • w')) = (algebraMap K K' a * j2 b) • gY j2 (w ⊗ₜ w') := by
  rw [gY_tmul, gY_tmul, mapDR_smul', pullback_kahler_smul, smul_mul_smul_comm]
end GlobalTheory.WH.PullCoc
