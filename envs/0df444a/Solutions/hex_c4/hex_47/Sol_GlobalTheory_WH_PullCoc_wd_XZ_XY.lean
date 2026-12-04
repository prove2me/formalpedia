-- Prove2me | solution 1 for GlobalTheory.WH.PullCoc.wd_XZ_XY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:01.276923+00:00
-- url     : https://prove2.me/submissions/0f7f45cf-8ded-470c-84e1-7e5f8348b281

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
import Theorems.hex_ba.hex_eb.Thm_GlobalTheory_WH_PullCoc_wd_comp
import Theorems.hex_5b.hex_94.Thm_GlobalTheory_WH_PullCoc_gY_XZ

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
theorem _root_.solution (j2 : K →ₐ[ℂ] K') :
    LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) ∘ₗ wd (XZ F K x) =
      wd (XY x) ∘ₗ LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) := by
  apply LinearMap.ext
  intro c
  exact wd_comp (gY j2) _ _ (gY_XZ x j2) c
end GlobalTheory.WH.PullCoc
